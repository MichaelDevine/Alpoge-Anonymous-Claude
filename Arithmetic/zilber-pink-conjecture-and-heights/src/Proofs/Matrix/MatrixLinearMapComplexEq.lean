import Proofs.Matrix.MatrixSubmoduleLinearMapEq9

namespace AuxNs2092.K

open Complex Matrix Topology

theorem aux_eq_lem_14150 {E A : Type} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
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

theorem ne_zero_of_complex_deriv_lem_3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E → ℂ} (hf : Differentiable ℂ f) (hn : f ≠ 0) : Dense {z | f z ≠ 0} := by
  have ha : AnalyticOnNhd ℂ f Set.univ :=
    complex_of_deriv_lem_4 isOpen_univ hf.differentiableOn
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

theorem eq_of_complex_lem_391 (s t : ℂ) : ex (s + t) = ex s * ex t := by
  simp only [ex, mul_add, Complex.exp_add]

theorem ne_zero_of_complex_lem_36 (s : ℂ) : ex s ≠ 0 := Complex.exp_ne_zero _

theorem aux_eq_lem_2972 : ex 0 = 1 := by simp [ex]

omit [DecidableEq n] in
theorem aux_eq_lem_2082 (a b c : V n) : sym (a + b) c = sym a c + sym b c := by
  simp only [sym, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem aux_eq_lem_7122 (a b c : V n) : sym a (b + c) = sym a b + sym a c := by
  simp only [sym, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem aux_eq_lem_7513 (r : ℝ) (a b : V n) : sym (r • a) b = r * sym a b := by
  simp only [sym, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem aux_eq_lem_9123 (r : ℝ) (a b : V n) : sym a (r • b) = r * sym a b := by
  simp only [sym, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem aux_eq_lem_13779 (a b : V n) : sym a b = - sym b a := by
  simp only [sym]; rw [dotProduct_comm a.1, dotProduct_comm a.2]; ring

omit [DecidableEq n] in
theorem aux_eq_zero_lem_719 (a : V n) : sym a 0 = 0 := by simp [sym]

theorem complex_eq_lem_363 (k : ℤ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← mul_zpow]; simp

theorem complex_eq_lem_355 (h : aux_sym_4990 Ω) (l : (n → ℤ) × (n → ℤ)) (y : V n) :
    aux_sym_4578 Ω (y + aux_sym_5846 l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(sym (aux_sym_5846 l) y : ℝ)) * aux_sym_4578 Ω y := by
  have := congrFun (h.complex_eq_lem_402 l) y
  simp only [aux_sym_79, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul] at this
  rw [mul_right_comm, ← this, mul_right_comm, ← eq_of_complex_lem_391]
  simp [aux_eq_lem_2972]

theorem aux_lem_19747 (h : aux_sym_4990 Ω) {a b c d : V n} (hs : a + b + c + d = 0) :
    aux_sym_8435 Ω 1 fun x => aux_sym_4578 Ω ((1 / 2 : ℝ) • x + a) * aux_sym_4578 Ω ((1 / 2 : ℝ) • x + b) *
      aux_sym_4578 Ω ((1 / 2 : ℝ) • x + c) * aux_sym_4578 Ω ((1 / 2 : ℝ) • x + d) := by
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  have := aux_sym_8435.aux_decl_100 (k := 1) h (α := Fin 4) (W := fun _ => Ω) (fun _ => h) (l := fun _ => 1)
    (G := fun i => aux_sym_79 1 (![a, b, c, d] i) (aux_sym_4578 Ω)) (fun i => h.aux_sym_5811.aux_sym_79 h _)
    (fun _ => (1 / 2 : ℝ) • LinearMap.id) (fun _ => (1 / 2 : ℂ) • (1 : Matrix n n ℂ))
    (fun _ x => by
      rw [← hP, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      funext i
      simp)
    (fun x y => by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, aux_eq_lem_7513,
        aux_eq_lem_9123, Fin.sum_univ_four]
      ring)
  convert this using 2 with x
  simp only [Fin.prod_univ_four, aux_sym_79, LinearMap.smul_apply, LinearMap.id_apply, ofReal_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set y := (1 / 2 : ℝ) • x
  have e : ex (sym a y) * ex (sym b y) * ex (sym c y) * ex (sym d y) = 1 := by
    rw [← eq_of_complex_lem_391, ← eq_of_complex_lem_391, ← eq_of_complex_lem_391, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← aux_eq_lem_2082, ← aux_eq_lem_2082, ← aux_eq_lem_2082, hs, aux_eq_lem_13779,
      aux_eq_zero_lem_719]
    simp [aux_eq_lem_2972]
  linear_combination (-(aux_sym_4578 Ω (y + a) * aux_sym_4578 Ω (y + b) * aux_sym_4578 Ω (y + c) * aux_sym_4578 Ω (y + d))) * e

theorem complex_sum_exists_lem_7 (h : aux_sym_4990 Ω) (hm : Even m) (h0 : m ≠ 0) {a b c d : V n} (hs : a + b + c + d = 0) :
    ∃ e : aux_sym_6119 n m → ℂ, ∀ x : V n, ∑ i, e i * aux_sym_317 m Ω x i =
      aux_sym_4578 Ω ((m / 2 : ℝ) • x + a) * aux_sym_4578 Ω ((m / 2 : ℝ) • x + b) *
      aux_sym_4578 Ω ((m / 2 : ℝ) • x + c) * aux_sym_4578 Ω ((m / 2 : ℝ) • x + d) := by
  obtain ⟨e, he⟩ := h.aux_decl_369 hm h0 (aux_lem_19747 h hs) (fun l => by
    obtain ⟨k, rfl⟩ := hm
    funext x
    have e1 : (1 / 2 : ℝ) • (x + ((k + k : ℕ) : ℝ) • aux_sym_5846 l) =
        (1 / 2 : ℝ) • x + aux_sym_5846 ((k : ℤ) • l) := by
      ext i <;> simp [aux_sym_5846] <;> ring
    have e2 : ((k + k : ℕ) : ℝ) • aux_sym_5846 l = (2 : ℝ) • aux_sym_5846 ((k : ℤ) • l) := by
      ext i <;> simp [aux_sym_5846] <;> ring
    simp only [aux_sym_79, e1]
    rw [e2]
    generalize (k : ℤ) • l = l'
    have aux_sym_7858 : x = (2 : ℝ) • (1 / 2 : ℝ) • x := by rw [smul_smul]; simp
    generalize (1 / 2 : ℝ) • x = y at aux_sym_7858
    subst aux_sym_7858
    simp only [add_right_comm y (aux_sym_5846 l'), complex_eq_lem_355 h]
    have s := complex_eq_lem_363 (l'.1 ⬝ᵥ l'.2)
    generalize (-1 : ℂ) ^ (l'.1 ⬝ᵥ l'.2) = ε at s
    have e : ex ((1 : ℝ) * sym ((2 : ℝ) • aux_sym_5846 l') ((2 : ℝ) • y)) * ex (-(sym (aux_sym_5846 l') (y + a) : ℝ)) *
        ex (-(sym (aux_sym_5846 l') (y + b) : ℝ)) * ex (-(sym (aux_sym_5846 l') (y + c) : ℝ)) *
        ex (-(sym (aux_sym_5846 l') (y + d) : ℝ)) = 1 := by
      have z : sym (aux_sym_5846 l') a + sym (aux_sym_5846 l') b + sym (aux_sym_5846 l') c + sym (aux_sym_5846 l') d = 0 := by
        rw [← aux_eq_lem_7122, ← aux_eq_lem_7122, ← aux_eq_lem_7122, hs, aux_eq_zero_lem_719]
      have z' := congrArg (fun r : ℝ => (r : ℂ)) z
      rw [← eq_of_complex_lem_391, ← eq_of_complex_lem_391, ← eq_of_complex_lem_391, ← eq_of_complex_lem_391, ← aux_eq_lem_2972]
      congr 1
      simp only [aux_eq_lem_7122, aux_eq_lem_7513, aux_eq_lem_9123]
      push_cast at z' ⊢
      linear_combination -z'
    have s2 : ε * ε * ε * ε = 1 := by rw [s, one_mul, s]
    linear_combination (aux_sym_4578 Ω (y + a) * aux_sym_4578 Ω (y + b) * aux_sym_4578 Ω (y + c) * aux_sym_4578 Ω (y + d)) *
      (ε * ε * ε * ε * e + s2))
  refine ⟨e, fun x => ?_⟩
  have := congrFun he ((m : ℝ) • x)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_smul] at this
  rw [show (m / 2 : ℝ) = 1 / 2 * m by ring, this]
  rfl

end AuxNs2092.K
