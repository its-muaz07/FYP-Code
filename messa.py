import mesa
import pandas as pd
import numpy as np
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
from matplotlib.backends.backend_tkagg import FigureCanvasTkAgg
import networkx as nx
import tkinter as tk
from tkinter import ttk
from enum import Enum
import time
import threading
import os
import ast
import json

class DeviceType(Enum):
    ENDPOINT = "Endpoint"
    ACCESS_POINT = "AccessPoint"
    ROUTER = "Router"
    SWITCH = "Switch"
    AGGREGATION_SWITCH = "AggregationSwitch"
    FIREWALL = "Firewall"
    SERVER = "Server"
    ISP = "ISP"

class NetworkDevice(mesa.Agent):
    def __init__(self, unique_id, model, device_type, name, ip, security_level=0.5):
        super().__init__(unique_id, model)
        self.device_type = device_type
        self.name = name
        self.ip = ip
        self.infected = False
        self.security_level = security_level
        self.connections = []
        self.infection_time = None
        self.newly_infected = False
        self.recovery_attempts = 0
        self.max_recovery_attempts = 3
        
    def step(self):
        self.newly_infected = False
        
        # If device is infected, try to spread virus and potentially recover
        if self.infected:
            self.spread_infection()
            self.attempt_recovery()
    
    def spread_infection(self):
        """Spread infection to connected devices based on virus-spread-chance"""
        for connected_device in self.connections:
            if not connected_device.infected:
                base_infection_prob = {
                    DeviceType.ENDPOINT: 0.7,
                    DeviceType.ACCESS_POINT: 0.6,
                    DeviceType.SWITCH: 0.5,
                    DeviceType.AGGREGATION_SWITCH: 0.4,
                    DeviceType.ROUTER: 0.5,
                    DeviceType.SERVER: 0.8,
                    DeviceType.FIREWALL: 0.3,
                    DeviceType.ISP: 0.2
                }.get(self.device_type, 0.5)
                
                target_resistance = connected_device.security_level
                
                if connected_device.device_type in [DeviceType.FIREWALL, DeviceType.AGGREGATION_SWITCH]:
                    target_resistance *= 1.8
                elif connected_device.device_type == DeviceType.ROUTER:
                    target_resistance *= 1.4
                
                # Apply virus-spread-chance parameter (0% to 100%)
                infection_prob = base_infection_prob * (1 - min(target_resistance, 0.95)) * self.model.virus_spread_chance
                
                if self.random.random() < infection_prob:
                    connected_device.infected = True
                    connected_device.infection_time = self.model.schedule.time
                    connected_device.newly_infected = True
                    self.model.new_infections_this_step.append((self.unique_id, connected_device.unique_id))
    
    def attempt_recovery(self):
        """Attempt to recover from infection based on recovery-chance (0% to 100%)"""
        if self.infected and self.infection_time is not None:
            # Devices can only start recovery attempts after being infected for at least 2 steps
            if self.model.schedule.time - self.infection_time >= 2:
                recovery_prob = self.model.recovery_chance
                
                # Adjust recovery probability based on device type
                recovery_multiplier = {
                    DeviceType.ENDPOINT: 0.8,
                    DeviceType.ACCESS_POINT: 0.9,
                    DeviceType.SWITCH: 1.0,
                    DeviceType.AGGREGATION_SWITCH: 1.2,
                    DeviceType.ROUTER: 1.1,
                    DeviceType.SERVER: 0.7,
                    DeviceType.FIREWALL: 1.5,
                    DeviceType.ISP: 1.3
                }.get(self.device_type, 1.0)
                
                recovery_prob *= recovery_multiplier
                
                # Increase recovery chance with each attempt (up to 2x boost)
                recovery_prob *= (1 + min(self.recovery_attempts * 0.2, 1.0))
                
                # Ensure probability doesn't exceed 100%
                recovery_prob = min(recovery_prob, 1.0)
                
                if self.random.random() < recovery_prob:
                    self.infected = False
                    self.infection_time = None
                    self.recovery_attempts = 0
                    self.model.recovered_devices_this_step.append(self.unique_id)
                    print(f"✅ {self.name} recovered from infection!")
                else:
                    self.recovery_attempts += 1
    
    def add_connection(self, device):
        if device not in self.connections:
            self.connections.append(device)

class NetworkInfectionModel(mesa.Model):
    def __init__(self, simulation_speed=1.0, infection_probability=0.7, recovery_chance=0.1, virus_spread_chance=1.0):
        super().__init__()
        self.simulation_speed = simulation_speed
        self.infection_probability = infection_probability
        self.recovery_chance = recovery_chance  # 0% to 100% chance to recover from infection
        self.virus_spread_chance = virus_spread_chance  # 0% to 100% multiplier for virus spread rate
        self.schedule = mesa.time.RandomActivation(self)
        self.grid = mesa.space.ContinuousSpace(100, 100, True)
        self.devices = []
        self.new_infections_this_step = []
        self.recovered_devices_this_step = []  # Track recovered devices
        self.running = False
        self.paused = False
        self.step_data = []
        
        self.network_graph = nx.Graph()  # NetworkX graph for visualization
        self.load_network_from_files()
        self.build_network_graph()
        
    def parse_properties(self, properties_str):
        """Parse properties string from CSV"""
        try:
            # Clean the string and parse as JSON
            cleaned = properties_str.replace("'", '"').replace('since:', '"since":').replace('link:', '"link":').replace('purpose:', '"purpose":').replace('provider:', '"provider":').replace('bandwidth:', '"bandwidth":').replace('model:', '"model":').replace('status:', '"status":').replace('role:', '"role":').replace('vendor:', '"vendor":').replace('os:', '"os":').replace('name:', '"name":').replace('AP:', '"AP":').replace('ip:', '"ip":')
            return json.loads(cleaned)
        except:
            # Fallback for simple cases
            return {}

    def load_network_from_files(self):
        """Load network topology from CSV files"""
        try:
            # Load devices from edges.csv (this contains node information)
            if os.path.exists('edges.csv'):
                devices_df = pd.read_csv('edges.csv')
                print(f"Loaded {len(devices_df)} devices from edges.csv")
                
                # Load connections from nodes.csv (this contains edge information)
                if os.path.exists('nodes.csv'):
                    connections_df = pd.read_csv('nodes.csv')
                    print(f"Loaded {len(connections_df)} connections from nodes.csv")
                    
                    self.create_network_from_data(devices_df, connections_df)
                else:
                    raise FileNotFoundError("nodes.csv file not found")
            else:
                raise FileNotFoundError("edges.csv file not found")
                
        except Exception as e:
            print(f"Error loading network files: {e}")
            # Fallback to creating a simple network
            self.create_fallback_network()
    
    def create_network_from_data(self, devices_df, connections_df):
        """Create network devices and connections from CSV data"""
        # Security levels for different device types
        security_levels = {
            "Endpoint": 0.3,
            "AccessPoint": 0.5,
            "Switch": 0.6,
            "AggregationSwitch": 0.8,
            "Router": 0.7,
            "Firewall": 0.9,
            "Server": 0.4,
            "ISP": 0.8
        }
        
        # Map labels to DeviceType enum
        label_to_device_type = {
            "Endpoint": DeviceType.ENDPOINT,
            "AccessPoint": DeviceType.ACCESS_POINT,
            "Switch": DeviceType.SWITCH,
            "AggregationSwitch": DeviceType.AGGREGATION_SWITCH,
            "Router": DeviceType.ROUTER,
            "Firewall": DeviceType.FIREWALL,
            "Server": DeviceType.SERVER,
            "ISP": DeviceType.ISP
        }
        
        # Create device lookup dictionary
        device_lookup = {}
        
        print("Creating devices from edges.csv:")
        # Create all devices first from edges.csv
        for _, row in devices_df.iterrows():
            node_id = row['nodeId']
            labels = ast.literal_eval(row['labels']) if isinstance(row['labels'], str) else row['labels']
            properties = self.parse_properties(row['properties'])
            
            # Determine device type from labels
            device_type_str = labels[0] if labels else "Endpoint"
            device_type = label_to_device_type.get(device_type_str, DeviceType.ENDPOINT)
            
            # Extract device properties
            name = properties.get('name', f"{device_type_str}{node_id}")
            ip = properties.get('ip', f"192.168.1.{node_id}")
            
            # Create device
            device = NetworkDevice(
                unique_id=node_id,
                model=self,
                device_type=device_type,
                name=name,
                ip=ip,
                security_level=security_levels.get(device_type_str, 0.5)
            )
            
            self.schedule.add(device)
            self.devices.append(device)
            device_lookup[node_id] = device
            
            print(f"  - {name} (ID: {node_id}, Type: {device_type.value}, IP: {ip})")
        
        print(f"\nCreated {len(self.devices)} devices total")
        
        # Count devices by type
        device_counts = {}
        for device in self.devices:
            dev_type = device.device_type.value
            device_counts[dev_type] = device_counts.get(dev_type, 0) + 1
        
        print("\nDevice Counts:")
        for dev_type, count in device_counts.items():
            print(f"  - {dev_type}: {count}")
        
        # Create connections from nodes.csv
        connection_count = 0
        print(f"\nCreating connections from nodes.csv:")
        for _, row in connections_df.iterrows():
            source_id = row['source']
            target_id = row['target']
            rel_type = row['relType']
            
            if source_id in device_lookup and target_id in device_lookup:
                source_device = device_lookup[source_id]
                target_device = device_lookup[target_id]
                
                source_device.add_connection(target_device)
                target_device.add_connection(source_device)
                connection_count += 1
                
                print(f"  - {source_device.name} ({source_id}) --{rel_type}--> {target_device.name} ({target_id})")
            else:
                print(f"  - WARNING: Connection {source_id} -> {target_id} has missing devices")
        
        print(f"\nCreated {connection_count} connections between devices")
        
        # Verify all devices have connections
        isolated_devices = [d for d in self.devices if len(d.connections) == 0]
        if isolated_devices:
            print(f"\nWarning: {len(isolated_devices)} devices have no connections:")
            for device in isolated_devices:
                print(f"  - {device.name} (ID: {device.unique_id})")
    
    def create_fallback_network(self):
        """Create a fallback network if CSV files are not available"""
        print("Creating fallback network...")
        
        # Create devices based on your exact counts
        devices_to_create = [
            (DeviceType.ENDPOINT, "Endpoint", "192.168.10.{}", 0.3, 100),
            (DeviceType.ACCESS_POINT, "AP", "10.0.1.{}", 0.5, 10),
            (DeviceType.SWITCH, "Switch", "10.0.10.{}", 0.6, 4),
            (DeviceType.AGGREGATION_SWITCH, "AggSwitch", "10.0.20.{}", 0.8, 2),
            (DeviceType.ROUTER, "Router", "10.0.0.{}", 0.7, 2),
            (DeviceType.FIREWALL, "Firewall", "10.0.40.{}", 0.9, 1),
            (DeviceType.SERVER, "Server", "172.16.0.{}", 0.4, 5),
            (DeviceType.ISP, "ISP", "203.0.113.{}", 0.8, 1),
            (DeviceType.SWITCH, "ServerSwitch", "10.0.30.{}", 0.6, 1)  # ServerSwitch1
        ]
        
        device_id = 0
        for device_type, name_prefix, ip_template, security, count in devices_to_create:
            for i in range(count):
                device = NetworkDevice(
                    unique_id=device_id,
                    model=self,
                    device_type=device_type,
                    name=f"{name_prefix}{i+1}",
                    ip=ip_template.format(device_id+1),
                    security_level=security
                )
                self.schedule.add(device)
                self.devices.append(device)
                device_id += 1
        
        # Create basic connections similar to your CSV structure
        device_lookup = {device.unique_id: device for device in self.devices}
        
        # Connect endpoints to access points (10 endpoints per AP)
        endpoints = [d for d in self.devices if d.device_type == DeviceType.ENDPOINT]
        aps = [d for d in self.devices if d.device_type == DeviceType.ACCESS_POINT]
        
        for i, endpoint in enumerate(endpoints):
            ap_index = i // 10  # 10 endpoints per AP
            if ap_index < len(aps):
                ap = aps[ap_index]
                endpoint.add_connection(ap)
                ap.add_connection(endpoint)
        
        # Connect APs to switches
        switches = [d for d in self.devices if d.device_type == DeviceType.SWITCH and "Server" not in d.name]
        for i, ap in enumerate(aps):
            switch_index = i // 3  # Rough grouping
            if switch_index < len(switches):
                switch = switches[switch_index]
                ap.add_connection(switch)
                switch.add_connection(ap)
        
        # Connect switches to aggregation switches
        agg_switches = [d for d in self.devices if d.device_type == DeviceType.AGGREGATION_SWITCH]
        for switch in switches:
            for agg_switch in agg_switches:
                switch.add_connection(agg_switch)
                agg_switch.add_connection(switch)
        
        # Connect aggregation switches to routers and firewall
        routers = [d for d in self.devices if d.device_type == DeviceType.ROUTER]
        firewalls = [d for d in self.devices if d.device_type == DeviceType.FIREWALL]
        
        for agg_switch in agg_switches:
            for router in routers:
                agg_switch.add_connection(router)
                router.add_connection(agg_switch)
            for firewall in firewalls:
                agg_switch.add_connection(firewall)
                firewall.add_connection(agg_switch)
        
        # Connect firewall to server switch
        server_switches = [d for d in self.devices if d.device_type == DeviceType.SWITCH and "Server" in d.name]
        servers = [d for d in self.devices if d.device_type == DeviceType.SERVER]
        
        for firewall in firewalls:
            for server_switch in server_switches:
                firewall.add_connection(server_switch)
                server_switch.add_connection(firewall)
        
        # Connect server switch to servers
        for server_switch in server_switches:
            for server in servers:
                server_switch.add_connection(server)
                server.add_connection(server_switch)
        
        # Connect routers to ISP
        isps = [d for d in self.devices if d.device_type == DeviceType.ISP]
        for router in routers:
            for isp in isps:
                router.add_connection(isp)
                isp.add_connection(router)
    
    def build_network_graph(self):
        """Build NetworkX graph for visualization"""
        # Clear existing graph
        self.network_graph.clear()
        
        # Add nodes
        for device in self.devices:
            self.network_graph.add_node(
                device.unique_id,
                device_type=device.device_type,
                name=device.name,
                infected=device.infected,
                newly_infected=device.newly_infected
            )
        
        # Add edges
        for device in self.devices:
            for connected_device in device.connections:
                self.network_graph.add_edge(device.unique_id, connected_device.unique_id)
    
    def infect_initial_device(self):
        """Infect one random endpoint to start the simulation"""
        endpoints = [d for d in self.devices if d.device_type == DeviceType.ENDPOINT]
        if endpoints:
            initial_infected = self.random.choice(endpoints)
            initial_infected.infected = True
            initial_infected.infection_time = 0
            initial_infected.newly_infected = True
            print(f"Initially infected: {initial_infected.name} (ID: {initial_infected.unique_id})")
    
    def count_infected_devices(self):
        return sum(1 for device in self.devices if device.infected)
    
    def count_healthy_devices(self):
        return sum(1 for device in self.devices if not device.infected)
    
    def count_recovered_devices(self):
        return len([d for d in self.devices if not d.infected and d.infection_time is not None])
    
    def step(self):
        if self.running and not self.paused:
            self.new_infections_this_step = []
            self.recovered_devices_this_step = []
            self.schedule.step()
            self.build_network_graph()  # Update graph after each step
            
            step_info = {
                'step': self.schedule.time,
                'infected_count': self.count_infected_devices(),
                'recovered_count': self.count_recovered_devices(),
                'new_infections': self.new_infections_this_step.copy(),
                'recovered_devices': self.recovered_devices_this_step.copy(),
                'infected_devices': [d.unique_id for d in self.devices if d.infected],
                'newly_infected': [d.unique_id for d in self.devices if d.newly_infected]
            }
            self.step_data.append(step_info)

class ModernInterface:
    def __init__(self):
        # Color scheme
        self.device_colors = {
            DeviceType.ENDPOINT: '#3498db',      # Blue
            DeviceType.ACCESS_POINT: '#2ecc71',  # Green
            DeviceType.SWITCH: '#f39c12',        # Orange
            DeviceType.AGGREGATION_SWITCH: '#e74c3c', # Red
            DeviceType.ROUTER: '#9b59b6',        # Purple
            DeviceType.FIREWALL: '#2c3e50',      # Dark Blue
            DeviceType.SERVER: '#e67e22',        # Carrot
            DeviceType.ISP: '#1abc9c'            # Turquoise
        }
        
        self.infected_color = '#e74c3c'  # Red
        self.recovered_color = '#27ae60'  # Green
        self.connection_color = '#bdc3c7'  # Gray
        self.infection_color = '#c0392b'  # Dark Red
        
        self.model = None
        self.setup_gui()
        
    def setup_gui(self):
        """Setup the modern GUI interface with separate sections"""
        self.root = tk.Tk()
        self.root.title("Network Infection Simulator - Professional Interface")
        self.root.geometry("1600x1000")
        self.root.configure(bg='#2c3e50')
        
        # Create main frames with clear separation
        self.setup_control_panel()
        self.setup_network_panel()
        self.setup_stats_panel()
        self.setup_status_bar()
        
        self.status_var.set("Ready - Click 'Setup Simulation' to load network from CSV files")
        
    def setup_control_panel(self):
        """Setup the left control panel"""
        control_frame = ttk.LabelFrame(self.root, text="🎮 Simulation Controls", padding=15)
        control_frame.grid(row=0, column=0, sticky='nsew', padx=10, pady=10, rowspan=2)
        
        # Parameters section
        params_frame = ttk.LabelFrame(control_frame, text="⚙️ Parameters", padding=10)
        params_frame.pack(fill='x', pady=5)
        
        # Simulation speed
        ttk.Label(params_frame, text="Simulation Speed:").grid(row=0, column=0, sticky='w', pady=5)
        self.speed_var = tk.DoubleVar(value=1.0)
        speed_scale = ttk.Scale(params_frame, from_=0.1, to=5.0, variable=self.speed_var, 
                               orient='horizontal', length=180)
        speed_scale.grid(row=0, column=1, sticky='w', pady=5, padx=5)
        self.speed_label = ttk.Label(params_frame, text="1.0x", width=5)
        self.speed_label.grid(row=0, column=2, sticky='w', pady=5, padx=5)
        
        # Infection probability
        ttk.Label(params_frame, text="Infection Probability:").grid(row=1, column=0, sticky='w', pady=5)
        self.prob_var = tk.DoubleVar(value=0.7)
        prob_scale = ttk.Scale(params_frame, from_=0.1, to=1.0, variable=self.prob_var,
                              orient='horizontal', length=180)
        prob_scale.grid(row=1, column=1, sticky='w', pady=5, padx=5)
        self.prob_label = ttk.Label(params_frame, text="70%", width=5)
        self.prob_label.grid(row=1, column=2, sticky='w', pady=5, padx=5)
        
        # UPDATED: Recovery chance (0% to 100%)
        ttk.Label(params_frame, text="Recovery Chance:").grid(row=2, column=0, sticky='w', pady=5)
        self.recovery_var = tk.DoubleVar(value=0.1)
        recovery_scale = ttk.Scale(params_frame, from_=0.0, to=1.0, variable=self.recovery_var,
                                 orient='horizontal', length=180)
        recovery_scale.grid(row=2, column=1, sticky='w', pady=5, padx=5)
        self.recovery_label = ttk.Label(params_frame, text="10%", width=5)
        self.recovery_label.grid(row=2, column=2, sticky='w', pady=5, padx=5)
        
        # UPDATED: Virus spread chance (0% to 100%)
        ttk.Label(params_frame, text="Virus Spread Chance:").grid(row=3, column=0, sticky='w', pady=5)
        self.virus_spread_var = tk.DoubleVar(value=1.0)
        virus_spread_scale = ttk.Scale(params_frame, from_=0.0, to=1.0, variable=self.virus_spread_var,
                                     orient='horizontal', length=180)
        virus_spread_scale.grid(row=3, column=1, sticky='w', pady=5, padx=5)
        self.virus_spread_label = ttk.Label(params_frame, text="100%", width=5)
        self.virus_spread_label.grid(row=3, column=2, sticky='w', pady=5, padx=5)
        
        # File info
        ttk.Label(params_frame, text="Data Source:").grid(row=4, column=0, sticky='w', pady=5)
        file_label = ttk.Label(params_frame, text="edges.csv, nodes.csv", foreground='green')
        file_label.grid(row=4, column=1, columnspan=2, sticky='w', pady=5, padx=5)
        
        # Bind scale updates
        speed_scale.configure(command=self.update_speed_label)
        prob_scale.configure(command=self.update_prob_label)
        recovery_scale.configure(command=self.update_recovery_label)
        virus_spread_scale.configure(command=self.update_virus_spread_label)
        
        # Control buttons
        button_frame = ttk.LabelFrame(control_frame, text="🎛️ Controls", padding=10)
        button_frame.pack(fill='x', pady=10)
        
        self.setup_btn = ttk.Button(button_frame, text="🔄 Setup Simulation", 
                                   command=self.setup_simulation)
        self.setup_btn.pack(fill='x', pady=3)
        
        self.start_btn = ttk.Button(button_frame, text="▶️ Start Simulation", 
                                   command=self.start_simulation, state='disabled')
        self.start_btn.pack(fill='x', pady=3)
        
        self.pause_btn = ttk.Button(button_frame, text="⏸️ Pause", 
                                   command=self.pause_simulation, state='disabled')
        self.pause_btn.pack(fill='x', pady=3)
        
        self.step_btn = ttk.Button(button_frame, text="⏭️ Step Once", 
                                  command=self.step_simulation, state='disabled')
        self.step_btn.pack(fill='x', pady=3)
        
        self.reset_btn = ttk.Button(button_frame, text="🔄 Reset", 
                                   command=self.reset_simulation, state='disabled')
        self.reset_btn.pack(fill='x', pady=3)
        
        # Color legend
        legend_frame = ttk.LabelFrame(control_frame, text="🎨 Device Colors", padding=10)
        legend_frame.pack(fill='x', pady=10)
        
        legend_text = tk.Text(legend_frame, height=12, width=25, font=('Arial', 9))
        legend_text.pack(fill='both', expand=True, padx=5, pady=5)
        legend_text.config(state='normal')
        
        for device_type, color in self.device_colors.items():
            legend_text.insert(tk.END, f"● {device_type.value}\n", f"color_{device_type.value}")
            legend_text.tag_configure(f"color_{device_type.value}", foreground=color, font=('Arial', 9, 'bold'))
        
        legend_text.insert(tk.END, f"\n● INFECTED\n", "infected")
        legend_text.tag_configure("infected", foreground=self.infected_color, font=('Arial', 9, 'bold'))
        
        legend_text.insert(tk.END, f"● RECOVERED\n", "recovered")
        legend_text.tag_configure("recovered", foreground=self.recovered_color, font=('Arial', 9, 'bold'))
        
        legend_text.config(state='disabled')
        
    def setup_network_panel(self):
        """Setup the center network visualization panel"""
        network_frame = ttk.LabelFrame(self.root, text="🌐 Network Graph Visualization", padding=10)
        network_frame.grid(row=0, column=1, sticky='nsew', padx=5, pady=10)
        
        # Create matplotlib figure for network graph
        self.fig_network = plt.figure(figsize=(10, 8))
        self.fig_network.patch.set_facecolor('#ecf0f1')
        self.ax_network = self.fig_network.add_subplot(111)
        
        self.canvas_network = FigureCanvasTkAgg(self.fig_network, master=network_frame)
        self.canvas_network.draw()
        self.canvas_network.get_tk_widget().pack(fill='both', expand=True)
        
        self.setup_network_plot()
        
    def setup_stats_panel(self):
        """Setup the right statistics panel"""
        stats_frame = ttk.LabelFrame(self.root, text="📊 Live Statistics & Charts", padding=10)
        stats_frame.grid(row=0, column=2, sticky='nsew', padx=10, pady=10)
        
        # Real-time statistics
        current_stats_frame = ttk.LabelFrame(stats_frame, text="📈 Current Status", padding=8)
        current_stats_frame.pack(fill='x', pady=5)
        
        self.stats_text = tk.Text(current_stats_frame, height=10, width=25, font=('Arial', 10))
        self.stats_text.pack(fill='both', expand=True, padx=5, pady=5)
        self.stats_text.config(state='disabled')
        
        # Device breakdown
        device_frame = ttk.LabelFrame(stats_frame, text="📋 Device Breakdown", padding=8)
        device_frame.pack(fill='x', pady=5)
        
        self.device_text = tk.Text(device_frame, height=6, width=25, font=('Arial', 9))
        self.device_text.pack(fill='both', expand=True, padx=5, pady=5)
        self.device_text.config(state='disabled')
        
        # Infection chart
        chart_frame = ttk.LabelFrame(stats_frame, text="📈 Infection Progression", padding=8)
        chart_frame.pack(fill='both', expand=True, pady=5)
        
        self.fig_chart = plt.figure(figsize=(6, 4))
        self.fig_chart.patch.set_facecolor('#ecf0f1')
        self.ax_chart = self.fig_chart.add_subplot(111)
        
        self.canvas_chart = FigureCanvasTkAgg(self.fig_chart, master=chart_frame)
        self.canvas_chart.draw()
        self.canvas_chart.get_tk_widget().pack(fill='both', expand=True)
        
        self.setup_chart_plot()
        
        # Configure grid weights
        self.root.grid_rowconfigure(0, weight=1)
        self.root.grid_columnconfigure(1, weight=2)
        self.root.grid_columnconfigure(2, weight=1)
        
    def setup_status_bar(self):
        """Setup the bottom status bar"""
        status_frame = ttk.Frame(self.root)
        status_frame.grid(row=1, column=1, columnspan=2, sticky='ew', padx=10, pady=5)
        
        self.status_var = tk.StringVar(value="Ready - Click 'Setup Simulation' to load network from CSV files")
        status_label = ttk.Label(status_frame, textvariable=self.status_var, 
                                relief='sunken', anchor='w', padding=8)
        status_label.pack(fill='x')
        
    def setup_network_plot(self):
        """Initialize the network plot"""
        self.ax_network.clear()
        self.ax_network.set_title("Network Topology Graph", fontsize=14, fontweight='bold', pad=20)
        self.ax_network.set_facecolor('#ffffff')
        self.ax_network.set_xticks([])
        self.ax_network.set_yticks([])
        
        # Add placeholder
        self.ax_network.text(0.5, 0.5, "Click 'Setup Simulation'\nto load network from CSV files", 
                           transform=self.ax_network.transAxes, ha='center', va='center',
                           fontsize=16, alpha=0.5)
        
        self.canvas_network.draw()
        
    def setup_chart_plot(self):
        """Initialize the chart plot"""
        self.ax_chart.clear()
        self.ax_chart.set_title("Infection Progression Over Time", fontsize=12, fontweight='bold')
        self.ax_chart.set_xlabel("Time Steps")
        self.ax_chart.set_ylabel("Device Count")
        self.ax_chart.grid(True, alpha=0.3)
        
        # Add placeholder
        self.ax_chart.text(0.5, 0.5, "Simulation data\nwill appear here", 
                         transform=self.ax_chart.transAxes, ha='center', va='center',
                         fontsize=12, alpha=0.5)
        
        self.canvas_chart.draw()
        
    def update_speed_label(self, event=None):
        self.speed_label.config(text=f"{self.speed_var.get():.1f}x")
        
    def update_prob_label(self, event=None):
        self.prob_label.config(text=f"{self.prob_var.get()*100:.0f}%")
        
    def update_recovery_label(self, event=None):
        self.recovery_label.config(text=f"{self.recovery_var.get()*100:.0f}%")
        
    def update_virus_spread_label(self, event=None):
        self.virus_spread_label.config(text=f"{self.virus_spread_var.get()*100:.0f}%")
        
    def setup_simulation(self):
        try:
            self.model = NetworkInfectionModel(
                simulation_speed=self.speed_var.get(),
                infection_probability=self.prob_var.get(),
                recovery_chance=self.recovery_var.get(),
                virus_spread_chance=self.virus_spread_var.get()
            )
            self.model.infect_initial_device()
            
            self.status_var.set(f"Network loaded! {len(self.model.devices)} devices ready. Click 'Start' or 'Step Once'")
            self.start_btn.config(state='normal')
            self.step_btn.config(state='normal')
            self.reset_btn.config(state='normal')
            self.pause_btn.config(state='disabled')
            
            self.update_visualization()
            self.update_statistics()
            
        except Exception as e:
            self.status_var.set(f"Error: {str(e)}")
            
    def start_simulation(self):
        if self.model:
            self.model.running = True
            self.model.paused = False
            self.status_var.set("Simulation running...")
            self.start_btn.config(state='disabled')
            self.pause_btn.config(state='normal')
            self.step_btn.config(state='disabled')
            self.setup_btn.config(state='disabled')
            
            self.simulation_thread = threading.Thread(target=self.run_simulation)
            self.simulation_thread.daemon = True
            self.simulation_thread.start()
            
    def pause_simulation(self):
        if self.model:
            self.model.paused = not self.model.paused
            if self.model.paused:
                self.status_var.set("Simulation paused")
                self.pause_btn.config(text="▶️ Resume")
            else:
                self.status_var.set("Simulation running...")
                self.pause_btn.config(text="⏸️ Pause")
                
    def step_simulation(self):
        if self.model:
            self.model.step()
            self.update_visualization()
            self.update_statistics()
            self.status_var.set(f"Step {self.model.schedule.time} completed")
            
    def reset_simulation(self):
        if self.model:
            self.model.running = False
            self.setup_simulation()
            self.pause_btn.config(text="⏸️ Pause", state='disabled')
            self.start_btn.config(state='normal')
            self.step_btn.config(state='normal')
            self.setup_btn.config(state='normal')
            
    def run_simulation(self):
        while (self.model and self.model.running and 
               self.model.count_infected_devices() < len(self.model.devices) and
               self.model.schedule.time < 1000):
            
            if not self.model.paused:
                self.model.step()
                
                self.root.after(0, self.update_visualization)
                self.root.after(0, self.update_statistics)
                
                time.sleep(1.0 / self.model.simulation_speed)
            else:
                time.sleep(0.1)
                
        if self.model:
            self.model.running = False
            self.root.after(0, lambda: self.status_var.set("Simulation completed!"))
            self.root.after(0, lambda: self.start_btn.config(state='normal'))
            self.root.after(0, lambda: self.step_btn.config(state='normal'))
            self.root.after(0, lambda: self.setup_btn.config(state='normal'))
            self.root.after(0, lambda: self.pause_btn.config(state='disabled', text="⏸️ Pause"))
            
    def update_visualization(self):
        if not self.model:
            return
            
        # Update network graph
        self.ax_network.clear()
        self.ax_network.set_title("Network Topology Graph", fontsize=14, fontweight='bold', pad=20)
        self.ax_network.set_facecolor('#ffffff')
        self.ax_network.set_xticks([])
        self.ax_network.set_yticks([])
        
        if hasattr(self.model, 'network_graph') and len(self.model.network_graph.nodes()) > 0:
            # Use spring layout for better graph visualization
            pos = nx.spring_layout(self.model.network_graph, k=3, iterations=100)
            
            # Draw edges
            for edge in self.model.network_graph.edges():
                node1, node2 = edge
                pos1 = pos[node1]
                pos2 = pos[node2]
                
                # Check if this is an infection path
                is_infection_path = (self.model.network_graph.nodes[node1]['infected'] and 
                                   self.model.network_graph.nodes[node2]['infected'])
                
                if is_infection_path:
                    color = self.infection_color
                    linewidth = 2.5
                    alpha = 0.8
                else:
                    color = self.connection_color
                    linewidth = 1
                    alpha = 0.4
                
                self.ax_network.plot([pos1[0], pos2[0]], [pos1[1], pos2[1]], 
                                   color=color, linewidth=linewidth, alpha=alpha)
            
            # Draw nodes
            for node_id in self.model.network_graph.nodes():
                node_data = self.model.network_graph.nodes[node_id]
                device_type = node_data['device_type']
                base_color = self.device_colors.get(device_type, '#95a5a6')
                
                # Determine node color based on state
                if node_data['infected']:
                    facecolor = self.infected_color
                else:
                    # Check if device was previously infected (recovered)
                    device = next((d for d in self.model.devices if d.unique_id == node_id), None)
                    if device and device.infection_time is not None and not device.infected:
                        facecolor = self.recovered_color  # Recovered devices
                    else:
                        facecolor = base_color  # Healthy devices
                
                edgecolor = base_color
                linewidth = 3 if node_data['infected'] else 2
                size = 300 if node_data.get('newly_infected', False) else 200
                
                self.ax_network.scatter(pos[node_id][0], pos[node_id][1], 
                                      s=size, facecolor=facecolor, edgecolor=edgecolor,
                                      linewidth=linewidth, alpha=0.9)
                
                # Label important devices
                if device_type in [DeviceType.ROUTER, DeviceType.FIREWALL, 
                                 DeviceType.SERVER, DeviceType.ISP, DeviceType.AGGREGATION_SWITCH]:
                    self.ax_network.text(pos[node_id][0], pos[node_id][1] + 0.05, 
                                       node_data['name'], ha='center', va='bottom', 
                                       fontsize=8, fontweight='bold',
                                       bbox=dict(boxstyle="round,pad=0.2", facecolor='white', alpha=0.8))
        
        self.canvas_network.draw()
        
        # Update chart
        self.update_chart()
        
    def update_chart(self):
        """Update the infection progression chart"""
        self.ax_chart.clear()
        
        if self.model and len(self.model.step_data) > 0:
            steps = [data['step'] for data in self.model.step_data]
            infected_counts = [data['infected_count'] for data in self.model.step_data]
            recovered_counts = [data['recovered_count'] for data in self.model.step_data]
            healthy_counts = [len(self.model.devices) - infected - recovered for infected, recovered in zip(infected_counts, recovered_counts)]
            
            self.ax_chart.plot(steps, infected_counts, 'r-', linewidth=3, label='Infected')
            self.ax_chart.plot(steps, recovered_counts, 'g-', linewidth=3, label='Recovered')
            self.ax_chart.plot(steps, healthy_counts, 'b-', linewidth=3, label='Healthy')
            
            self.ax_chart.fill_between(steps, infected_counts, alpha=0.3, color='red')
            self.ax_chart.fill_between(steps, recovered_counts, alpha=0.3, color='green')
            self.ax_chart.fill_between(steps, healthy_counts, alpha=0.3, color='blue')
            
            self.ax_chart.legend()
            self.ax_chart.set_xlim(0, max(10, max(steps)))
            self.ax_chart.set_ylim(0, len(self.model.devices))
            self.ax_chart.grid(True, alpha=0.3)
            self.ax_chart.set_xlabel("Time Steps")
            self.ax_chart.set_ylabel("Device Count")
            self.ax_chart.set_title("Infection Progression Over Time", fontsize=12, fontweight='bold')
        
        self.canvas_chart.draw()
        
    def update_statistics(self):
        if not self.model:
            return
            
        infected_count = self.model.count_infected_devices()
        recovered_count = self.model.count_recovered_devices()
        total_devices = len(self.model.devices)
        healthy_count = total_devices - infected_count - recovered_count
        infection_rate = (infected_count / total_devices) * 100
        recovery_rate = (recovered_count / total_devices) * 100
        
        stats_text = f"""Step: {self.model.schedule.time}
Total Devices: {total_devices}
Infected: {infected_count}
Recovered: {recovered_count}
Healthy: {healthy_count}
Infection Rate: {infection_rate:.1f}%
Recovery Rate: {recovery_rate:.1f}%
New Infections: {len(self.model.new_infections_this_step)}
New Recoveries: {len(self.model.recovered_devices_this_step)}
Speed: {self.speed_var.get():.1f}x
Infection Prob: {self.prob_var.get()*100:.0f}%
Recovery Chance: {self.recovery_var.get()*100:.0f}%
Virus Spread: {self.virus_spread_var.get()*100:.0f}%"""
        
        self.stats_text.config(state='normal')
        self.stats_text.delete(1.0, tk.END)
        self.stats_text.insert(1.0, stats_text)
        self.stats_text.config(state='disabled')
        
        # Update device breakdown
        device_counts = {}
        infected_by_type = {}
        recovered_by_type = {}
        
        for device in self.model.devices:
            dev_type = device.device_type.value
            device_counts[dev_type] = device_counts.get(dev_type, 0) + 1
            if device.infected:
                infected_by_type[dev_type] = infected_by_type.get(dev_type, 0) + 1
            elif device.infection_time is not None:  # Recovered
                recovered_by_type[dev_type] = recovered_by_type.get(dev_type, 0) + 1
        
        device_text = "Device Breakdown:\n"
        for dev_type, count in device_counts.items():
            infected = infected_by_type.get(dev_type, 0)
            recovered = recovered_by_type.get(dev_type, 0)
            healthy = count - infected - recovered
            device_text += f"\n{dev_type}:\n  Healthy: {healthy}, Infected: {infected}, Recovered: {recovered}"
        
        self.device_text.config(state='normal')
        self.device_text.delete(1.0, tk.END)
        self.device_text.insert(1.0, device_text)
        self.device_text.config(state='disabled')
        
    def run(self):
        self.root.mainloop()

def main():
    print("🚀 Starting Professional Network Infection Simulator...")
    print("📱 Loading network from CSV files...")
    
    app = ModernInterface()
    app.run()

if __name__ == "__main__":
    main()