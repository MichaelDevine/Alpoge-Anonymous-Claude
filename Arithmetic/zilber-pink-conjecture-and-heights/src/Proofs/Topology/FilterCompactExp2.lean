module

public import Proofs.Topology.FilterExpLog16
public import Proofs.Topology.FilterExpLog19

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1352
variable {V : Type} {aux_sym_10136 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (aux_sym_10136 v)]
  [∀ v, Fintype (Wo v)]

abbrev auxDef_8336 (aux_sym_10136 Wo : V → Type) (m ν : ℕ) : Type :=
  (∀ s : aux_sym_311 V m, Fin ν → aux_sym_10136 s.1.2 × Wo s.1.2) → ℚ

abbrev auxDef_9585 (y : V → AuxNs119) (m : ℕ) (s : aux_sym_311 V m) : AuxNs119 := sumDef_135 y s.1

def AuxNs4259 (T : (∀ v, aux_sym_10136 v × Wo v) → ℚ) (m R ν : ℕ) (a : auxDef_8336 aux_sym_10136 Wo m ν) : Prop :=
  ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ a = ((prodDef_28 T m R).aux_sym_9569 ν).aux_decl_17 u θ

variable {T : (∀ v, aux_sym_10136 v × Wo v) → ℚ} {m R ν n : ℕ} {ι : Type}

def aux_sym_97 (A : Type) (n ν : ℕ) : (Fin (n * ν) → A) ≃ (Fin n → Fin ν → A) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl A)).trans (Equiv.curry _ _ _)

omit [∀ v, Fintype (Wo v)] in
theorem aux_lem_25630 {a : ι → auxDef_8336 aux_sym_10136 Wo m ν} (h : ∀ i, AuxNs4259 T m R ν (a i))
    (w : Fin n → ι) :
    AuxNs4259 T m R (n * ν) fun x => aux_sym_1590 a w fun s => aux_sym_97 _ n ν (x s) := by
  choose u θ hθ ha using h
  obtain ⟨u', θ', h_step_23956, he⟩ := AuxStruct302.prod_lem_89 (prodDef_28 T m R) n ν (u ∘ w) (θ ∘ w) fun _ ↦ hθ _
  refine ⟨u', θ', h_step_23956, funext fun x ↦ ?_⟩
  rw [he]
  simp only [aux_sym_1590, ha]
  rfl

theorem AuxNs4259.aux_lem_5412 {a : auxDef_8336 aux_sym_10136 Wo m ν} (h : AuxNs4259 T m R ν a) (h0 : a ≠ 0)
    (n : ℕ) :
    ∃ a' : auxDef_8336 aux_sym_10136 Wo m (n * ν), AuxNs4259 T m R _ a' ∧ a' ≠ 0 ∧
      ∀ (G : Flat) (p : aux_sym_311 V m → AuxNs119), G.val (aux_sym_2072 a' p) = n * G.val (aux_sym_2072 a p) := by
  let a' : auxDef_8336 aux_sym_10136 Wo m (n * ν) := fun x ↦
    aux_sym_1590 (fun _ : Unit ↦ a) (fun _ : Fin n ↦ ()) fun s ↦ aux_sym_97 _ n ν (x s)
  have e : AuxNs2333 a' (aux_sym_9569 n a) := AuxNs2333.aux_lem_132 (fun s ↦ aux_sym_97 _ n ν) fun _ ↦ rfl
  exact ⟨a', aux_lem_25630 (fun _ ↦ h) _, e.2.aux_sym_81.aux_sym_356 (aux_sym_9249 h0 n),
    fun G p ↦ (G.congr e p).trans (G.pow a p n)⟩

theorem aux_lem_19667 [Nonempty V] (h0 : T ≠ 0) (y : V → AuxNs119) {c s : ℝ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) {K : Set Flat}
    (hK : IsCompact K) (h_step_7003 : ∀ G ∈ K, AuxNs3422 G T y c) (hs : ∀ G ∈ K, s < G.val (aux_sym_2072 T y))
    (m : ℕ) :
    ∃ (r h_step_20693 : ℕ), 0 < h_step_20693 ∧ ∀ ν, h_step_20693 ∣ ν → ∃ a : Fin r → auxDef_8336 aux_sym_10136 Wo m ν,
      (∀ i, AuxNs4259 T m R ν (a i) ∧ a i ≠ 0) ∧
      ∀ G ∈ K, ∃ i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (aux_sym_2072 (a i) (auxDef_9585 y m)) := by
  classical
  have hM := pow_pos (Nat.cast_add_one_pos (α := ℝ) m) (Fintype.card V)
  have low : ∀ G ∈ K, ∃ ν > 0, ∃ b, (AuxNs4259 T m R ν b ∧ b ≠ 0) ∧
      ν * (m + 1) ^ Fintype.card V * s < G.val (aux_sym_2072 b (auxDef_9585 y m)) := fun G hG ↦ by
    have hε := half_pos (mul_pos hM (sub_pos.2 (hs G hG)))
    obtain ⟨ν, hν, u, θ, hθ, aux_sym_8036, aux_sym_8976⟩ := card_ne_zero_of_log_sum_lem G h0 y (h_step_7003 G hG) hR hc m hε
    exact ⟨ν, hν, _, ⟨⟨u, θ, hθ, rfl⟩, aux_sym_8036⟩, by nlinarith [mul_pos (Nat.cast_pos.2 hν) hε]⟩
  choose! nu h_step_13830 b hb hlt using low
  let U : K → Set Flat := fun G ↦
    {G' | nu G.1 * (m + 1) ^ Fintype.card V * s < G'.val (aux_sym_2072 (b G.1) (auxDef_9585 y m))}
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U
    (fun _ ↦ isOpen_lt continuous_const (Flat.aux_sym_380 _))
    fun G hG ↦ Set.mem_iUnion.2 ⟨⟨G, hG⟩, hlt G hG⟩
  have key : ∀ (i : K) (ν : ℕ), nu i.1 ∣ ν → ∃ c, (AuxNs4259 T m R ν c ∧ c ≠ 0) ∧
      ∀ G ∈ U i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (aux_sym_2072 c (auxDef_9585 y m)) := by
    rintro ⟨G, hG⟩ ν ⟨k, rfl⟩
    rw [mul_comm]
    obtain ⟨a', ha', hne', aux_sym_1515⟩ := (hb G hG).1.aux_lem_5412 (hb G hG).2 k
    refine ⟨a', ⟨ha', hne'⟩, fun G' hG' ↦ ?_⟩
    have := mul_le_mul_of_nonneg_left (le_of_lt hG') (Nat.cast_nonneg (α := ℝ) k)
    rw [aux_sym_1515]; push_cast; linarith
  refine ⟨t.card, ∏ i ∈ t, nu i.1, prod_pos fun i _ ↦ h_step_13830 i.1 i.2, fun ν hν ↦ ?_⟩
  choose c hc using fun i : t ↦ key i.1 ν ((dvd_prod_of_mem _ i.2).trans hν)
  refine ⟨c ∘ t.equivFin.symm, fun _ ↦ (hc _).1, fun G hG ↦ ?_⟩
  obtain ⟨i, hi, h_step_28050⟩ := Set.mem_iUnion₂.1 (ht hG)
  exact ⟨t.equivFin ⟨i, hi⟩, by simpa using (hc ⟨i, hi⟩).2 G h_step_28050⟩

theorem exp_log_le_lem_119 {a : ι → auxDef_8336 aux_sym_10136 Wo m ν} (ha : ∀ i, AuxNs4259 T m R ν (a i))
    {ord : V → ℕ} {h : ℝ} (hT : AuxNs3219 T ord h) (hR : 0 < R) (w : Fin n → ι) (z) :
    |(aux_sym_1590 a w z : ℝ)| ≤ Real.exp (n * ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  choose u θ hθ e using ha
  simp only [aux_sym_1590, Rat.cast_prod, abs_prod]
  calc _ ≤ ∏ _k : Fin n, Real.exp (ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) :=
        prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ by
          rw [e]; exact exp_log_le_lem_94 hT hR (hθ _) _
    _ = _ := by rw [Fin.prod_const, ← Real.exp_nat_mul]; ring_nf

theorem log_card_le_lem_106 (F : Flat) (y : V → AuxNs119) (hT : Integral T) (h0 : T ≠ 0)
    {Y : (∀ v, aux_sym_10136 v × Wo v) → ℚ} (hY : Integral Y) {N : ℕ}
    (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (aux_sym_2072 Y y) ≤ F.val (aux_sym_2072 T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν n : ℕ) (ε : ℝ),
      Flat.aux_sym_9435 (auxDef_9585 y m) * Real.log ((n * ν : ℕ) + 1) ≤ ε * (n * ν : ℕ) →
      ∀ {ι : Type} (a : ι → auxDef_8336 aux_sym_10136 Wo m ν), (∀ i, AuxNs4259 T m R ν (a i)) → ∀ w : Fin n → ι,
      ∃ B, aux_sym_7087 F (auxDef_9585 y m) (aux_sym_1590 a w) B
        (N ^ ⌊(1 - κ) * ((n * ν : ℕ) * (m + 1) ^ Fintype.card V)⌋₊) (H * ν * n)
        (ν * (m + 1) ^ Fintype.card V *
          (F.val (aux_sym_2072 T y) + Flat.aux_sym_9435 y * Real.log 4 - κ * η + ε) * n) := by
  obtain ⟨H, hH⟩ := exp_log_ne_zero_lem_8 F y hT h0 hY hN hη hκ hF m R
  refine ⟨H, fun ν n ε hε ι a ha w ↦ ?_⟩
  obtain ⟨u, θ, hθ, he⟩ := aux_lem_25630 ha w
  obtain ⟨b, h_step_32617, h_step_12549, h_step_30018, h_step_35645⟩ := hH (n * ν) u θ hθ
  refine ⟨fun z ↦ b fun s ↦ (aux_sym_97 _ n ν).symm (z s), fun z ↦ h_step_32617 _,
    fun z ↦ (h_step_12549 _).trans_eq (by push_cast; ring_nf), fun z ↦ ?_, fun hB ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h_step_30018 fun s ↦ (aux_sym_97 _ n ν).symm (z s)
    exact ⟨k, by rw [← hk, ← congrFun he]; simp⟩
  have hres : AuxNs451 _ b := AuxNs451.sub' (fun s ↦ (aux_sym_97 _ n ν).symm) fun _ ↦ rfl
  have := h_step_35645 (hres.aux_sym_356 hB)
  have := mul_le_mul_of_nonneg_left hε (pow_nonneg (Nat.cast_add_one_pos (α := ℝ) m).le
    (Fintype.card V))
  refine (F.aux_sym_81 hres _).trans ?_
  push_cast at *
  nlinarith

end aux_sym_4249.AuxNs65.AuxNs1352
