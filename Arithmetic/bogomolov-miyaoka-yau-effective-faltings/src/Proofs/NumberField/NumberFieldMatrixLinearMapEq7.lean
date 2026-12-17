import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Proofs.Matrix.MatrixComplexFinsetEq11

section

open aux_sym_4781.AuxNs5192
namespace aux_sym_4781.AuxNs5210

open Complex Matrix Topology

theorem aux_eq_lem_8953 {E A : Type} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E]
    [CommGroup A] {S : Set E} (ho : IsOpen S) (hd : Dense S) {h : E → A} {s₀ : E} {c : A}
    (H : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x + y + z + w = s₀ → h x * h y * h z * h w = c) :
    ∃ (χ : E → A) (C : A), (∀ x y, χ (x + y) = χ x * χ y) ∧ ∀ w ∈ S, h w = C * χ w := by
  have aux_sym_9003 : ∀ s : E, IsOpen {z | s - z ∈ S} := fun s => ho.preimage (by fun_prop)
  have d1 : ∀ s : E, Dense {z | s - z ∈ S} := fun s =>
    hd.preimage (Homeomorph.subLeft s).isOpenMap
  have aux_sym_6212 : ∀ s : E, IsOpen {z | s + z ∈ S} := fun s => ho.preimage (by fun_prop)
  have d2 : ∀ s : E, Dense {z | s + z ∈ S} := fun s =>
    hd.preimage (Homeomorph.addLeft s).isOpenMap
  have e1 : ∀ s : E, ∃ z, z ∈ S ∧ s - z ∈ S := fun s =>
    (hd.inter_of_isOpen_left (d1 s) ho).nonempty
  choose w hw using e1
  let φ : E → A := fun s => h (w s) * h (s - w s)
  have aux_sym_7635 : ∀ s z, z ∈ S → s - z ∈ S → h z * h (s - z) * φ (s₀ - s) = c := by
    intro s z a b
    rw [← H z a (s - z) b _ (hw (s₀ - s)).1 _ (hw (s₀ - s)).2 (by abel)]
    simp only [φ, mul_assoc]
  have aux_sym_4725 : ∀ x y, x ∈ S → y ∈ S → φ (x + y) = h x * h y := by
    intro x y a b
    have p := aux_sym_7635 (x + y) x a (by simpa using b)
    have q := aux_sym_7635 (x + y) _ (hw _).1 (hw _).2
    rw [← q] at p
    have := mul_right_cancel p
    simp only [add_sub_cancel_left] at this
    exact this.symm
  have aux_sym_5959 : ∀ s t, φ s * φ t = φ 0 * φ (s + t) := by
    intro s t
    obtain ⟨z, ⟨⟨aux_sym_7014, aux_sym_619⟩, aux_sym_2634⟩, aux_sym_6603⟩ := (((hd.inter_of_isOpen_left (d1 s) ho).inter_of_isOpen_right
      (d1 0) (aux_sym_9003 0)).inter_of_isOpen_right (d2 t) (aux_sym_6212 t)).nonempty
    have a := aux_sym_4725 _ _ aux_sym_7014 aux_sym_619
    have b := aux_sym_4725 _ _ aux_sym_2634 aux_sym_6603
    have c := aux_sym_4725 _ _ aux_sym_7014 aux_sym_2634
    have d := aux_sym_4725 _ _ aux_sym_619 aux_sym_6603
    rw [show z + (s - z) = s by abel] at a
    rw [show 0 - z + (t + z) = t by abel] at b
    rw [show z + (0 - z) = 0 by abel] at c
    rw [show s - z + (t + z) = s + t by abel] at d
    rw [a, b, c, d]
    exact mul_mul_mul_comm _ _ _ _
  refine ⟨fun s => φ s / φ 0, φ (w 0) / h (w 0), fun x y => ?_, fun x hx => ?_⟩
  · rw [div_mul_div_comm, aux_sym_5959, mul_div_mul_left_eq_div]
  · rw [div_mul_div_comm, aux_sym_5959, aux_sym_4725 _ _ (hw 0).1 hx, mul_comm (φ 0), mul_div_mul_right_eq_div,
      mul_div_cancel_left]

theorem ne_zero_of_complex_deriv_lem_4 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {f : E → ℂ} (hf : Differentiable ℂ f) (hn : f ≠ 0) : Dense {z | f z ≠ 0} := by
  have ha : AnalyticOnNhd ℂ f Set.univ :=
    complex_of_deriv_lem_2 isOpen_univ hf.differentiableOn
  intro z
  by_contra hz
  apply hn
  have : f =ᶠ[𝓝 z] 0 := by
    rw [mem_closure_iff_frequently, Filter.not_frequently] at hz
    filter_upwards [hz] with y hy
    simpa using hy
  funext y
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z)
    this (Set.mem_univ y)

variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {m : ℕ}

omit [DecidableEq n] in
theorem aux_eq_lem_12721 (a b c : auxDef_5114 n) :
    auxDef_850 (a + b) c = auxDef_850 a c + auxDef_850 b c := by
  simp only [auxDef_850, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem aux_eq_lem_2030 (a b c : auxDef_5114 n) :
    auxDef_850 a (b + c) = auxDef_850 a b + auxDef_850 a c := by
  simp only [auxDef_850, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem aux_eq_lem_1561 (r : ℝ) (a b : auxDef_5114 n) :
    auxDef_850 (r • a) b = r * auxDef_850 a b := by
  simp only [auxDef_850, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem aux_eq_lem_13792 (r : ℝ) (a b : auxDef_5114 n) :
    auxDef_850 a (r • b) = r * auxDef_850 a b := by
  simp only [auxDef_850, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem aux_eq_lem_7925 (a b : auxDef_5114 n) :
    auxDef_850 a b = - auxDef_850 b a := by
  simp only [auxDef_850]; rw [dotProduct_comm a.1, dotProduct_comm a.2]; ring

omit [DecidableEq n] in
theorem aux_eq_zero_lem_1142 (a : auxDef_5114 n) : auxDef_850 a 0 = 0 := by simp [auxDef_850]

theorem complex_eq_lem_721 (k : ℤ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← mul_zpow]; simp

theorem complex_eq_lem_394 (h : AuxNs628 Ω) (l : (n → ℤ) × (n →
    ℤ)) (y : auxDef_5114 n) :
    matrixComplexDef_110 Ω (y + aux_sym_1429 l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * complexExpDef_7
      (-(auxDef_850 (aux_sym_1429 l) y : ℝ)) * matrixComplexDef_110 Ω y := by
  have := congrFun (h.complex_eq_lem_72 l) y
  simp only [aux_decl_655, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul] at this
  rw [mul_right_comm, ← this, mul_right_comm, ← eq_of_complex_lem_1045]
  simp [aux_eq_lem_15405]

theorem aux_lem_1331 (h : AuxNs628 Ω) {a b c d : auxDef_5114 n}
    (hs : a + b + c + d = 0) :
    AuxNs4011 Ω 1 fun x => matrixComplexDef_110 Ω ((1 / 2 : ℝ) • x + a) * matrixComplexDef_110 Ω
      ((1 / 2 : ℝ) • x + b) *
      matrixComplexDef_110 Ω ((1 / 2 : ℝ) • x + c) * matrixComplexDef_110 Ω ((1 / 2 : ℝ) • x + d) := by
  obtain ⟨P, hP⟩ := h.complex_eq_lem_496
  have := AuxNs4011.aux_decl_100 (k := 1) h (α := Fin 4) (W := fun _ => Ω) (fun _ =>
    h) (l := fun _ => 1)
    (G := fun i => aux_decl_655 1 (![a, b, c, d] i) (matrixComplexDef_110 Ω)) (fun i =>
      h.aux_lem_17611.aux_decl_655 h _)
    (fun _ => (1 / 2 : ℝ) • LinearMap.id) (fun _ => (1 / 2 : ℂ) • (1 : Matrix n n ℂ))
    (fun _ x => by
      rw [← hP, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      funext i
      simp)
    (fun x y => by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, aux_eq_lem_1561,
        aux_eq_lem_13792, Fin.sum_univ_four]
      ring)
  convert this using 2 with x
  simp only [Fin.prod_univ_four, aux_decl_655, LinearMap.smul_apply, LinearMap.id_apply,
    ofReal_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set y := (1 / 2 : ℝ) • x
  have e : complexExpDef_7 (auxDef_850 a y) * complexExpDef_7 (auxDef_850 b y) * complexExpDef_7
    (auxDef_850 c y) * complexExpDef_7 (auxDef_850 d y) = 1 := by
    rw [← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← aux_eq_lem_12721, ← aux_eq_lem_12721, ← aux_eq_lem_12721, hs, aux_eq_lem_7925,
      aux_eq_zero_lem_1142]
    simp [aux_eq_lem_15405]
  linear_combination (-(matrixComplexDef_110 Ω (y + a) * matrixComplexDef_110 Ω (y + b) * matrixComplexDef_110 Ω
    (y + c) * matrixComplexDef_110 Ω (y + d))) * e

theorem complex_sum_exists_lem_5 (h : AuxNs628 Ω) (hm : Even m) (h0 : m ≠ 0)
    {a b c d : auxDef_5114 n} (hs : a + b + c + d = 0) :
    ∃ e : auxDef_246 n m → ℂ, ∀ x : auxDef_5114 n, ∑ i, e i * auxDef_6720 m Ω x i =
      matrixComplexDef_110 Ω ((m / 2 : ℝ) • x + a) * matrixComplexDef_110 Ω ((m / 2 : ℝ) • x + b) *
      matrixComplexDef_110 Ω ((m / 2 : ℝ) • x + c) * matrixComplexDef_110 Ω ((m / 2 : ℝ) • x + d) := by
  obtain ⟨e, he⟩ :=
    h.complex_sum_eq_lem_35 hm h0 (aux_lem_1331 h hs) (fun l => by
    obtain ⟨k, rfl⟩ := hm
    funext x
    have e1 : (1 / 2 : ℝ) • (x + ((k + k : ℕ) : ℝ) • aux_sym_1429 l) =
        (1 / 2 : ℝ) • x + aux_sym_1429 ((k : ℤ) • l) := by
      ext i <;> simp [aux_sym_1429] <;> ring
    have e2 : ((k + k : ℕ) : ℝ) • aux_sym_1429 l = (2 : ℝ) • aux_sym_1429 ((k : ℤ) • l) := by
      ext i <;> simp [aux_sym_1429] <;> ring
    simp only [aux_decl_655, e1]
    rw [e2]
    generalize (k : ℤ) • l = l'
    have aux_sym_7858 : x = (2 : ℝ) • (1 / 2 : ℝ) • x := by rw [smul_smul]; simp
    generalize (1 / 2 : ℝ) • x = y at aux_sym_7858
    subst aux_sym_7858
    simp only [add_right_comm y (aux_sym_1429 l'), complex_eq_lem_394 h]
    have s := complex_eq_lem_721 (l'.1 ⬝ᵥ l'.2)
    generalize (-1 : ℂ) ^ (l'.1 ⬝ᵥ l'.2) = ε at s
    have e : complexExpDef_7 ((1 : ℝ) * auxDef_850 ((2 : ℝ) • aux_sym_1429 l') ((2 : ℝ) • y)) * complexExpDef_7
      (-(auxDef_850 (aux_sym_1429 l') (y + a) : ℝ)) *
        complexExpDef_7 (-(auxDef_850 (aux_sym_1429 l') (y + b) : ℝ)) * complexExpDef_7
          (-(auxDef_850 (aux_sym_1429 l') (y + c) : ℝ)) *
        complexExpDef_7 (-(auxDef_850 (aux_sym_1429 l') (y + d) : ℝ)) = 1 := by
      have z : auxDef_850 (aux_sym_1429 l') a + auxDef_850
        (aux_sym_1429 l') b + auxDef_850 (aux_sym_1429 l') c + auxDef_850
        (aux_sym_1429 l') d = 0 := by
        rw [← aux_eq_lem_2030, ← aux_eq_lem_2030, ← aux_eq_lem_2030, hs,
          aux_eq_zero_lem_1142]
      have z' := congrArg (fun r : ℝ => (r : ℂ)) z
      rw [← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045, ← aux_eq_lem_15405]
      congr 1
      simp only [aux_eq_lem_2030, aux_eq_lem_1561, aux_eq_lem_13792]
      push_cast at z' ⊢
      linear_combination -z'
    have s2 : ε * ε * ε * ε = 1 := by rw [s, one_mul, s]
    linear_combination (matrixComplexDef_110 Ω (y + a) * matrixComplexDef_110 Ω (y + b) * matrixComplexDef_110 Ω
      (y + c) * matrixComplexDef_110 Ω (y + d)) *
      (ε * ε * ε * ε * e + s2))
  refine ⟨e, fun x => ?_⟩
  have := congrFun he ((m : ℝ) • x)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_smul] at this
  rw [show (m / 2 : ℝ) = 1 / 2 * m by ring, this]
  rfl

end aux_sym_4781.AuxNs5210

end

section

open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5210

open Complex ComplexConjugate NumberField
variable {σ σ' : RingAut ℂ} {τ τ' : ℂ} {κ N M M₀ L : ℕ} {F G W : ℂ → ℂ} {e : auxDef_6726 →+* ℂ}

open Matrix in
theorem complex_eq_of_matrix_linear_map_lem {n : Type} [Fintype n] [DecidableEq n]
    {Ω Ω' : Matrix n n ℂ} {m : ℕ} [NeZero m]
    {F F' : auxDef_5114 n → ℂ} (h : AuxNs628 Ω) (h' : AuxNs628 Ω') (hm : Even m)
      (hF : AuxNs4011 Ω 1 F) (hF' : AuxNs4011 Ω' 1 F')
    (hn : F ≠ 0) (hl : ∀ l, aux_decl_655 1 ((m : ℝ) • aux_sym_1429 l) F = F) (hl' : ∀ l,
      aux_decl_655 1 ((m : ℝ) • aux_sym_1429 l) F' = F')
    (T : auxDef_5114 n →ₗ[ℝ] auxDef_5114 n) (Λ : AddSubgroup (auxDef_5114 n)) {c : ℂ}
    (h₁ : ∀ l, ∃ l', T (aux_sym_1429 l) = aux_sym_1429 (l + (2 : ℤ) • l'))
    (h₂ : ∀ l l', T (aux_sym_1429 l) = (m : ℝ) • aux_sym_1429 l' → ∃ l'',
      aux_sym_1429 l = (m : ℝ) • aux_sym_1429 l'')
    (h₃ : ∀ a ∈ Λ, σ (F a) = c * F' (T a))
    (h₄ : ∀ a ∈ Λ, ∀ b ∈ Λ, σ (complexExpDef_7 (auxDef_850 a b)) = complexExpDef_7 (auxDef_850 (T a) (T b)))
    (h₅ : ∀ l, aux_sym_1429 l ∈ Λ) (h₆ : ∀ b : auxDef_246 n m, auxDef_9866 b ∈ Λ) :
    ∃ d : ℂ, ∀ a ∈ Λ, σ (matrixComplexDef_110 Ω a) = d * matrixComplexDef_110 Ω' (T a) := by
  have k : (Fintype.card (auxDef_246 n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((complex_card_eq_lem_17 (m := m) (F := F)).trans_ne (smul_ne_zero k hn))
  obtain ⟨c₀, hc⟩ := complex_eq_lem_600 h hm hF hl b
  have c0 : c₀ ≠ 0 := by
    rintro rfl
    exact hb (by rw [hc, zero_smul])
  choose U hU using h₁
  obtain ⟨u, hu⟩ := aux_eq_lem_3381 b
  have hu' : (m : ℝ) • T (auxDef_9866 b) = aux_sym_1429 (u + (2 : ℤ) • U u) := by
    rw [← map_smul, hu, hU]
  obtain ⟨c₁, hc'⟩ := complex_eq_lem_559 h' hm hF' hl' hu'
  choose r hr using fun c : auxDef_246 n m => aux_eq_lem_2996 (m := m)
    (auxDef_12637 c + (2 : ℤ) • U (auxDef_12637 c))
  choose w hw using fun c => hr c 0
  simp only [show auxDef_12637 (0 : auxDef_246 n m) = 0 from rfl, zero_add] at hw
  have inj : Function.Injective r := fun c c' e => by
    obtain ⟨l, hl⟩ := h₂ (auxDef_12637 c + (-1 : ℤ) • auxDef_12637 c') (w c + (-1 : ℤ) • w c') (by
      rw [aux_eq_lem_5877, aux_eq_lem_14980, map_add, map_smul, hU, hU, hw, hw, e]
      simp only [aux_eq_lem_5877, aux_eq_lem_14980]
      push_cast
      module)
    rw [← Int.cast_natCast, ← aux_eq_lem_14980] at hl
    exact aux_eq_lem_15643 (l := l) (by rw [← aux_injective_lem_80 hl]; simp)
  have key : ∀ a ∈ Λ, σ c₀ * σ (matrixComplexDef_110 Ω a) = c * c₁ * matrixComplexDef_110 Ω' (T a) := fun a ha => by
    have y := sub_mem ha (h₆ b)
    have e := congrArg σ (congrFun hc (a - auxDef_9866 b))
    have e' := congrFun hc' (T (a - auxDef_9866 b))
    rw [complexSumDef_39, ← (Finite.injective_iff_bijective.1 inj).sum_comp
      fun c => complexExpDef_7 (-2 * auxDef_850 (T (auxDef_9866 b))
        (aux_sym_1429 (auxDef_12637 c))) • complexDef_20 (auxDef_12637 c) F'] at e'
    rw [Finset.sum_congr rfl fun c _ =>
      (aux_lem_28960 hm hl' hu' (auxDef_12637 (r c)) (w c)).symm] at e'
    simp only [← hw] at e'
    simp only [aux_sym_4475, complexDef_20, aux_decl_655, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, sub_add_cancel, map_sum,
      map_mul, ← hU, ← map_add, ofReal_one, one_mul] at e e'
    rw [h₄ _ (h₆ b) _ y] at e
    refine mul_left_cancel₀ (ne_zero_of_complex_lem_14 (auxDef_850 (T (auxDef_9866 b))
      (T (a - auxDef_9866 b)))) ?_
    rw [mul_left_comm, ← e, mul_left_comm, mul_assoc, ← e', Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have a1 := h₄ _ (neg_mem (add_mem (h₆ b) (h₆ b))) _ (h₅ (auxDef_12637 l))
    rw [map_neg, map_add, aux_eq_lem_11572, aux_eq_lem_11572, aux_eq_lem_10640,
      aux_eq_lem_10640, ← two_mul,
      ← two_mul] at a1
    push_cast at a1
    rw [neg_mul, neg_mul, a1, h₄ _ (h₅ _) _ y, h₃ _ (add_mem y (h₅ _)), aux_eq_lem_11303,
      map_zpow₀, map_neg,
      map_one, ← aux_eq_lem_11303,
        eq_of_complex_lem_233 (s := ((auxDef_12637 l + (2 : ℤ) • U (auxDef_12637 l)).1 ⬝ᵥ
        (auxDef_12637 l + (2 : ℤ) • U (auxDef_12637 l)).2 :
          ℤ)) (t := ((auxDef_12637 l).1 ⬝ᵥ (auxDef_12637 l).2 : ℤ))
        ((auxDef_12637 l).1 ⬝ᵥ (U (auxDef_12637 l)).2 + (U (auxDef_12637 l)).1 ⬝ᵥ
          (auxDef_12637 l).2 + 2 * ((U (auxDef_12637 l)).1 ⬝ᵥ (U (auxDef_12637 l)).2)) (by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, Prod.smul_fst,
        Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring)]
    ring
  exact ⟨(σ c₀)⁻¹ * (c * c₁), fun a ha => by
    rw [mul_assoc, ← key a ha, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]⟩

end aux_sym_4781.AuxNs5210

end
