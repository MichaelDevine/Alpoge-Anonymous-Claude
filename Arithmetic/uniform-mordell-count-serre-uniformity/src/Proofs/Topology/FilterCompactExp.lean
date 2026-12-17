module

public import Proofs.Topology.FilterExpLog5
public import Proofs.Topology.FilterExpLog8

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1352
variable {V : Type} {aux_sym_10136 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (aux_sym_10136 v)] [∀ v, Fintype (Wo v)]

abbrev auxDef_8336 (aux_sym_10136 Wo : V → Type) (m ν : ℕ) : Type := (∀ s : aux_sym_311 V m, Fin ν → aux_sym_10136 s.1.2 × Wo s.1.2) → ℚ

abbrev auxDef_9585 (y : V → AuxNs119) (m : ℕ) (s : aux_sym_311 V m) : AuxNs119 := sumDef_135 y s.1

def AuxNs4259 (T : (∀ v, aux_sym_10136 v × Wo v) → ℚ) (m R ν : ℕ) (a : auxDef_8336 aux_sym_10136 Wo m ν) : Prop :=
  ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ a = ((prodDef_28 T m R).aux_sym_9569 ν).aux_decl_17 u θ

variable {T : (∀ v, aux_sym_10136 v × Wo v) → ℚ} {m R ν n : ℕ} {ι : Type}

def aux_sym_97 (A : Type) (n ν : ℕ) : (Fin (n * ν) → A) ≃ (Fin n → Fin ν → A) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl A)).trans (Equiv.curry _ _ _)

omit [∀ v, Fintype (Wo v)] in
theorem aux_lem_25630 {a : ι → auxDef_8336 aux_sym_10136 Wo m ν} (h : ∀ i, AuxNs4259 T m R ν (a i)) (w : Fin n → ι) :
    AuxNs4259 T m R (n * ν) fun x => aux_sym_1590 a w fun s => aux_sym_97 _ n ν (x s) := by
  choose u θ hθ ha using h
  obtain ⟨u', θ', h_step_23956, h'⟩ := (prodDef_28 T m R).prod_lem_89 n ν (fun k => u (w k)) (fun k => θ (w k)) fun k => hθ _
  refine ⟨u', θ', h_step_23956, funext fun x => ?_⟩
  rw [h', aux_sym_1590]
  exact prod_congr rfl fun k _ => by rw [ha]; rfl

theorem AuxNs4259.aux_lem_5412 {a : auxDef_8336 aux_sym_10136 Wo m ν} (h : AuxNs4259 T m R ν a) (h0 : a ≠ 0) (n : ℕ) :
    ∃ a' : auxDef_8336 aux_sym_10136 Wo m (n * ν), AuxNs4259 T m R _ a' ∧ a' ≠ 0 ∧
      ∀ (G : Flat) (p : aux_sym_311 V m → AuxNs119), G.val (aux_sym_2072 a' p) = n * G.val (aux_sym_2072 a p) := by
  have e : AuxNs2333 (fun x => aux_sym_1590 (fun _ : Unit => a) (fun _ : Fin n => ()) fun s => aux_sym_97 _ n ν (x s))
      (aux_sym_9569 n a) := AuxNs2333.aux_lem_132 (fun _ => aux_sym_97 _ n ν) fun _ => rfl
  exact ⟨_, aux_lem_25630 (fun _ => h) _, e.2.aux_sym_81.aux_sym_356 (aux_sym_9249 h0 n),
    fun G p => by rw [G.congr e, G.pow]⟩

theorem aux_lem_19667 [Nonempty V] (h0 : T ≠ 0) (y : V → AuxNs119) {c s : ℝ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) {K : Set Flat} (hK : IsCompact K)
    (h_step_7003 : ∀ G ∈ K, AuxNs3422 G T y c) (hs : ∀ G ∈ K, s < G.val (aux_sym_2072 T y)) (m : ℕ) :
    ∃ (r h_step_20693 : ℕ), 0 < h_step_20693 ∧ ∀ ν, h_step_20693 ∣ ν → ∃ a : Fin r → auxDef_8336 aux_sym_10136 Wo m ν, (∀ i, AuxNs4259 T m R ν (a i) ∧ a i ≠ 0) ∧
      ∀ G ∈ K, ∃ i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (aux_sym_2072 (a i) (auxDef_9585 y m)) := by
  have one (G : K) : ∃ ν > 0, ∃ a : auxDef_8336 aux_sym_10136 Wo m ν, AuxNs4259 T m R ν a ∧ a ≠ 0 ∧
      ν * (m + 1) ^ Fintype.card V * s < G.1.val (aux_sym_2072 a (auxDef_9585 y m)) := by
    have hε := sub_pos.2 (hs G G.2)
    obtain ⟨ν, hν, u, θ, hθ, ha, aux_sym_6589⟩ := card_ne_zero_of_log_sum_lem G h0 y (h_step_7003 G G.2) hR hc m (half_pos hε)
    refine ⟨ν, hν, _, ⟨u, θ, hθ, rfl⟩, ha, lt_of_lt_of_le ?_ aux_sym_6589⟩
    have hB : (1 : ℝ) ≤ (m + 1) ^ Fintype.card V := one_le_pow₀ (by simp)
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left (by nlinarith) (by exact_mod_cast hν)
  choose ν hν a aux_sym_446 ha aux_sym_6589 using one
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun G : K => {G' : Flat | ν G * (m + 1) ^ Fintype.card V * s < G'.val (aux_sym_2072 (a G) (auxDef_9585 y m))})
    (fun G => isOpen_lt continuous_const (Flat.aux_sym_380 _)) fun G hG => Set.mem_iUnion.2 ⟨⟨G, hG⟩, aux_sym_6589 _⟩
  refine ⟨#t, ∏ G ∈ t, ν G, prod_pos fun G _ => hν G, fun ν' hν' => ?_⟩
  have pow (G : t) : ∃ a' : auxDef_8336 aux_sym_10136 Wo m ν', (AuxNs4259 T m R ν' a' ∧ a' ≠ 0) ∧ ∀ G' : Flat,
      ν G * (m + 1) ^ Fintype.card V * s < G'.val (aux_sym_2072 (a G) (auxDef_9585 y m)) →
      ν' * (m + 1) ^ Fintype.card V * s ≤ G'.val (aux_sym_2072 a' (auxDef_9585 y m)) := by
    obtain ⟨n, rfl⟩ := exists_eq_mul_left_of_dvd ((dvd_prod_of_mem ν G.2).trans hν')
    obtain ⟨a', h1, h2, h3⟩ := (aux_sym_446 G).aux_lem_5412 (ha G) n
    refine ⟨a', ⟨h1, h2⟩, fun G' hG' => ?_⟩
    rw [h3, Nat.cast_mul, mul_assoc, mul_assoc, ← mul_assoc (ν G : ℝ)]
    exact mul_le_mul_of_nonneg_left hG'.le n.cast_nonneg
  choose a' h1 h2 using pow
  refine ⟨fun i => a' (t.equivFin.symm i), fun i => h1 _, fun G hG => ?_⟩
  obtain ⟨G₀, hG₀, h⟩ := Set.mem_iUnion₂.1 (ht hG)
  exact ⟨t.equivFin ⟨G₀, hG₀⟩, by simpa only [Equiv.symm_apply_apply] using h2 ⟨G₀, hG₀⟩ G h⟩

theorem exp_log_le_lem_119 {a : ι → auxDef_8336 aux_sym_10136 Wo m ν} (ha : ∀ i, AuxNs4259 T m R ν (a i)) {ord : V → ℕ} {h : ℝ}
    (hT : AuxNs3219 T ord h) (hR : 0 < R) (w : Fin n → ι) (z) :
    |(aux_sym_1590 a w z : ℝ)| ≤ Real.exp (n * ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  obtain ⟨u, θ, hθ, he⟩ := aux_lem_25630 ha w
  have := exp_log_le_lem_94 (u := u) hT hR hθ fun s => (aux_sym_97 _ n ν).symm (z s)
  rw [← he, Nat.cast_mul] at this
  simpa only [Equiv.apply_symm_apply] using this

theorem log_card_le_lem_106 (F : Flat) (y : V → AuxNs119) (hT : Integral T) (h0 : T ≠ 0) {Y : (∀ v, aux_sym_10136 v × Wo v) → ℚ}
    (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (aux_sym_2072 Y y) ≤ F.val (aux_sym_2072 T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν n : ℕ) (ε : ℝ), Flat.aux_sym_9435 (auxDef_9585 y m) * Real.log ((n * ν : ℕ) + 1) ≤ ε * (n * ν : ℕ) →
      ∀ {ι : Type} (a : ι → auxDef_8336 aux_sym_10136 Wo m ν), (∀ i, AuxNs4259 T m R ν (a i)) → ∀ w : Fin n → ι,
      ∃ B, aux_sym_7087 F (auxDef_9585 y m) (aux_sym_1590 a w) B (N ^ ⌊(1 - κ) * ((n * ν : ℕ) * (m + 1) ^ Fintype.card V)⌋₊)
        (H * ν * n) (ν * (m + 1) ^ Fintype.card V * (F.val (aux_sym_2072 T y) + Flat.aux_sym_9435 y * Real.log 4 - κ * η + ε) * n) := by
  obtain ⟨H, hH⟩ := exp_log_ne_zero_lem_8 F y hT h0 hY hN hη hκ hF m R
  refine ⟨H, fun ν n ε hε ι a ha w => ?_⟩
  obtain ⟨u, θ, hθ, he⟩ := aux_lem_25630 ha w
  obtain ⟨A, h1, h2, h3, h4⟩ := hH (n * ν) u θ hθ
  have res : AuxNs451 (fun z => A fun s => (aux_sym_97 _ n ν).symm (z s)) A :=
    AuxNs451.sub' (fun _ => (aux_sym_97 _ n ν).symm) fun _ => rfl
  refine ⟨fun z => A fun s => (aux_sym_97 _ n ν).symm (z s), fun z => h1 _, fun z => ?_, fun z => ?_, fun aux_sym_8036 => ?_⟩
  · exact (h2 _).trans_eq (by push_cast; ring_nf)
  · simpa only [← he, Equiv.apply_symm_apply] using h3 fun s => (aux_sym_97 _ n ν).symm (z s)
  · refine (F.aux_sym_81 res _).trans ((h4 (res.aux_sym_356 aux_sym_8036)).trans ?_)
    have := mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ (m + 1) ^ Fintype.card V)
    push_cast at this ⊢
    linarith

end aux_sym_4249.AuxNs65.AuxNs1352
