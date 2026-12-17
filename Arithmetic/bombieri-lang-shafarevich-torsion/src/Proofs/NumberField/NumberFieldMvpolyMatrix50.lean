import Proofs.NumberField.NumberFieldMvpolyMatrixEq22
import Proofs.MvPolynomial.MvpolyPolyMatrixEq23
import Proofs.MvPolynomial.MvpolyTraceSubmodule

namespace AuxNs4304

open AuxNs2092.K Matrix aux_sym_5167.aux_sym_6953 MvPolynomial

variable {g M n : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {K : Type} [Field K]

private theorem aux_sym_909 (hM : aux_sym_408 g ∣ M) : 4 ∣ M :=
  ((Dvd.intro (2 ^ (g + 2) * (g + 2).factorial) (by unfold aux_sym_5756; ring) : 4 ∣ aux_sym_5756 g).mul_right _).trans hM

private theorem ring_hom_complex_iff_of_mvpoly_lem (i : K →+* ℂ) (θ : (Fin g → ℂ) → aux_sym_10374 g M → ℂ)
    (G : MvPolynomial (aux_sym_10374 g M) K) :
    G ∈ RingHom.ker (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) fun c z => θ z c) ↔
      ∀ z, eval₂ i (θ z) G = 0 := by
  rw [RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => Eq.congr_left ?_
  exact eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) _ _ G

private theorem eval_iff_of_mvpoly_ring_hom_lem_2 (i : K →+* ℂ) (G : MvPolynomial (aux_sym_10374 g M) K) :
    G ∈ mvpolyMatrixIdealDef_10 K i Ω M ↔ ∀ z, eval₂ i (aux_sym_3667 M Ω z) G = 0 :=
  ring_hom_complex_iff_of_mvpoly_lem i _ G

private theorem of_ring_hom_complex_lem_19 (M₀ : M ≠ 0) (h₄ : 4 ∣ M) (h : aux_sym_4990 Ω) {i : K →+* ℂ}
    {y : aux_sym_10374 g M → K} (hy : ringHomComplexDef_4 i (matrixComplexDef_138 M Ω) y) :
    AuxNs352 i y (matrixComplexDef_138 M Ω) := by
  obtain ⟨κ, hκ⟩ := hy
  refine ⟨κ, ?_, hκ⟩
  rintro rfl
  refine aux_sym_4990.aux_ne_zero_lem_1108 h (even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)) M₀ 0 (funext fun b => ?_)
  have value : complexDef_561 b * aux_sym_4578 Ω (aux_sym_283 b) = 0 :=
    (aux_eq_lem_6215 h.1 b).symm.trans ((congrFun hκ b).trans (zero_mul _))
  have e : aux_sym_4578 Ω (aux_sym_283 b) = 0 := (mul_eq_zero.1 value).resolve_left (Complex.exp_ne_zero _)
  rw [AuxNs2092.K.aux_sym_317, aux_sym_79, smul_zero, zero_add, e, mul_zero, Pi.zero_apply]

private theorem aux_exists_lem_505 (z : AuxNs4635 g M K) (M₀ : M ≠ 0) :
    ∃ y : aux_sym_10374 g M → K, AuxNs352 z.i y (matrixComplexDef_138 M z.Ω) := by
  obtain ⟨ζ, e⟩ := z.root
  obtain ⟨κ, aux_sym_6518, hκ⟩ := z.aux_sym_8965
  refine ⟨fun b => ζ ^ (∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)) * z.y b, κ, aux_sym_6518, funext fun b => ?_⟩
  have phase : z.i (ζ ^ (∑ j, (b.1 j : ℕ) * (b.2 j : ℕ))) = complexDef_561 b := by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, e, ← zpow_natCast, ← eq_of_complex_lem_414, complexDef_561]
    congr 1
    simp only [dotProduct, aux_sym_822, aux_sym_283]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have value : aux_sym_4578 z.Ω (aux_sym_283 b) = κ * z.i (z.y b) := congrFun hκ b
  rw [aux_eq_lem_6215 z.aux_sym_5808.1, value, Pi.smul_apply, Function.comp_apply, map_mul, phase,
    smul_eq_mul, mul_left_comm]

private theorem eq_of_mvpoly_ring_hom_lem_50 {ι : Type} (i : K →+* ℂ) (k : ℕ) (G : MvPolynomial ι K) :
    map i (homogeneousComponent k G) = homogeneousComponent k (map i G) := by
  ext d
  simp only [coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

private theorem eval_iff_of_mvpoly_ring_hom_lem_3 (hg : g ≠ 0) (M₀ : M ≠ 0) (h : aux_sym_4990 Ω) (i : K →+* ℂ)
    (σ : aux_sym_10374 g M → aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ)
    (G : MvPolynomial (aux_sym_10374 g M) K) :
    (∀ z, eval₂ i (fun c => ε c * aux_sym_3667 M Ω z (σ c)) G = 0) ↔
      ∀ k z, eval₂ i (fun c => ε c * aux_sym_3667 M Ω z (σ c)) (homogeneousComponent k G) = 0 := by
  refine ⟨fun hG k z => ?_, fun hG z => ?_⟩
  · rw [← eval_map, eq_of_mvpoly_ring_hom_lem_50]
    exact eval_eq_zero_of_mvpoly_complex_lem_15 hg M₀ h σ ε (fun z => (eval_map _ _ _).trans (hG z)) k z
  · rw [← sum_homogeneousComponent G, eval₂_sum]
    exact Finset.sum_eq_zero fun k _ => hG k z

private theorem eval_iff_of_number_field_mvpoly_lem_2 [NumberField K] {i s : K →+* ℂ} (M₀ : M ≠ 0) (hM : aux_sym_408 g ∣ M)
    (hn : n.Coprime M) {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (hs : s ζ = ex (2 / M ^ 2) ^ n) (h : aux_sym_4990 Ω) (h' : aux_sym_4990 Ω')
    {y : aux_sym_10374 g M → K} (hy : AuxNs352 i y (matrixComplexDef_138 M Ω))
    (hy' : AuxNs352 s y (matrixComplexDef_127 M n Ω' 0)) (G : MvPolynomial (aux_sym_10374 g M) K) :
    (∀ z, eval₂ i (aux_sym_3667 M Ω z) G = 0) ↔ ∀ z, eval₂ s (matrixComplexDef_127 M n Ω' z) G = 0 := by
  rcases eq_or_ne g 0 with rfl | hg
  · have one (W : Matrix (Fin 0) (Fin 0) ℂ) (z) (j : K →+* ℂ) :
        eval₂ j (aux_sym_3667 M W z) G = 0 ↔ eval 1 G = 0 := by
      rw [← map_eq_zero_iff j j.injective, ← coe_eval₂Hom, eval, map_eval₂Hom, RingHom.comp_id]
      simp only [Pi.one_apply, map_one, funext (eq_of_matrix_complex_lem_129 W z)]
    have twist (z) : matrixComplexDef_127 M n Ω' z = aux_sym_3667 M Ω' z :=
      (funext fun c => congrArg (matrixComplexDef_56 M Ω' z) (Subsingleton.elim _ _)).trans (eq_of_complex_lem_443 h' z)
    simp only [twist, one]
  · obtain ⟨σ, ε, -, -, -, twist⟩ := aux_lem_25526 (g := g) M₀ (aux_sym_909 hM) hn
    have e (z) : matrixComplexDef_127 M n Ω' z = fun c => ε c * aux_sym_3667 M Ω' z (σ c) := funext fun c => twist Ω' z c h'
    have left := eval_iff_of_mvpoly_ring_hom_lem_3 hg M₀ h i id 1 G
    have right := eval_iff_of_mvpoly_ring_hom_lem_3 hg M₀ h' s σ ε G
    simp only [Pi.one_apply, one_mul, id] at left
    simp only [← e] at right
    rw [left, right]
    exact forall_congr' fun k =>
      eval_iff_of_mvpoly_lem_7 M₀ hM hi hs h h' hy hy' (homogeneousComponent_isHomogeneous k G)

private theorem ideal_mem_of_mvpoly_ring_hom_lem [NumberField K] {i : K →+* ℂ} (M₀ : M ≠ 0) (hM : aux_sym_408 g ∣ M)
    {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (h : aux_sym_4990 Ω) {y : aux_sym_10374 g M → K}
    (hy : AuxNs352 i y (matrixComplexDef_138 M Ω)) {k : ℕ} (hk : k ≠ 0) {G : MvPolynomial (aux_sym_10374 g M) ℂ}
    (hG : G.IsHomogeneous k) (zero : ∀ z, eval (aux_sym_3667 M Ω z) G = 0) :
    G ∈ Ideal.map (map i) (mvpolyMatrixIdealDef_10 K i Ω M) := by
  obtain ⟨m, hm⟩ := number_field_matrix_le_lem_9
    (Nat.le_of_dvd (Nat.pos_of_ne_zero M₀) ((Dvd.intro _ rfl).trans hM)) (aux_sym_909 hM) hk
  obtain ⟨F, _, _, _, z, rfl, rfl, -⟩ := hm Ω h K i y (hy.imp fun _ e => e.2)
  obtain ⟨w, hw⟩ := aux_exists_lem_505 z (mul_ne_zero M₀ hk)
  obtain ⟨ξ, hξ⟩ := z.root
  obtain ⟨x, hx⟩ := mvpoly_ring_hom_iff_lem_4 M₀ (aux_sym_909 hM) hk (ξ ^ 2) w
  have square : z.i (ξ ^ 2) = ex (2 / (M * k : ℕ) ^ 2) ^ 1 := by
    rw [map_pow, hξ, ← zpow_natCast, ← eq_of_complex_lem_414, pow_one]
    congr 1
    push_cast
    ring
  have points := (hx z.i 1 z.Ω (Nat.coprime_one_left _) square h (by rw [eq_of_complex_lem_443 h]; exact hw)).2
  simp only [eq_of_complex_lem_443 h] at points
  have comap : mvpolyMatrixIdealDef_10 K (z.i.comp (algebraMap K F)) z.Ω M =
      (mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) z.Ω M).comap (map (z.i.comp (algebraMap K F))) := by
    ext P
    simp only [Ideal.mem_comap, eval_iff_of_mvpoly_ring_hom_lem_2, eval₂_id, eval_map]
  have := Module.Finite.of_restrictScalars_finite ℚ K F
  refine Submodule.span_induction ?_ (Ideal.zero_mem _) (fun _ _ _ _ => Ideal.add_mem _)
    (fun c P _ hP => smul_eq_C_mul P c ▸ Ideal.mul_mem_left _ _ hP)
    (submodule_complex_eq_zero_of_mvpoly_lem z.i x hG ((points G hG).1 zero))
  rintro _ ⟨H, ⟨hH, aux_sym_597⟩, rfl⟩
  rw [comap]
  refine ideal_alg_hom_mem_of_mvpoly_lem z.i fun s hs => ?_
  have base := (points _ (hH.map z.i)).2 fun a => by
    rw [eval_map, ← eval₂_comp, aux_sym_597, map_zero]
  have conjugate := (eval_iff_of_mvpoly_lem_7 (n := 1) (i := z.i) (s := s) (ζ := algebraMap K F ζ)
    (y := algebraMap K F ∘ y) M₀ hM hi (by rw [pow_one, ← hi, ← hs]; rfl) h h hy
    (by rw [eq_of_complex_lem_443 h]; rw [← hs] at hy; exact hy) hH).1 fun v => (eval_map _ _ _).symm.trans (base v)
  simpa only [eval_iff_of_mvpoly_ring_hom_lem_2, eval₂_id, eval_map, eq_of_complex_lem_443 h] using conjugate

private theorem ideal_ring_hom_eq_of_number_field_lem [NumberField K] {i : K →+* ℂ} (M₀ : M ≠ 0) (hM : aux_sym_408 g ∣ M)
    {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (h : aux_sym_4990 Ω) {y : aux_sym_10374 g M → K}
    (hy : AuxNs352 i y (matrixComplexDef_138 M Ω)) :
    Ideal.map (map i) (mvpolyMatrixIdealDef_10 K i Ω M) = mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) Ω M := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun P hP => ?_) fun G hG => ?_
  · simpa only [Ideal.mem_comap, eval_iff_of_mvpoly_ring_hom_lem_2, eval₂_id, eval_map] using hP
  rw [eval_iff_of_mvpoly_ring_hom_lem_2] at hG
  rcases eq_or_ne g 0 with rfl | hg
  · have reduce (P : MvPolynomial (aux_sym_10374 0 M) ℂ) :
        P - C (eval 1 P) ∈ Ideal.map (map i) (mvpolyMatrixIdealDef_10 K i Ω M) := by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa only [map_add, add_sub_add_comm] using add_mem hp hq
      | mul_X p c hp =>
        have generator : map i (X c - 1) ∈ Ideal.map (map i) (mvpolyMatrixIdealDef_10 K i Ω M) :=
          Ideal.mem_map_of_mem _ ((eval_iff_of_mvpoly_ring_hom_lem_2 _ _).2 fun z => by simp [eq_of_matrix_complex_lem_129])
        convert add_mem (Ideal.mul_mem_left _ p generator) hp using 1
        simp only [map_mul, map_sub, map_X, map_one, eval_X, Pi.one_apply]
        ring
    have value : eval 1 G = 0 := by
      rw [← hG 0, funext (eq_of_matrix_complex_lem_129 Ω 0)]
      rfl
    simpa [value] using reduce G
  · have parts := eval_iff_of_mvpoly_ring_hom_lem_3 hg M₀ h (RingHom.id ℂ) id 1 G
    simp only [Pi.one_apply, one_mul, id] at parts
    rw [← sum_homogeneousComponent G]
    refine sum_mem fun k _ => ?_
    rcases eq_or_ne k 0 with rfl | hk
    · have constant := parts.1 hG 0 0
      rw [homogeneousComponent_zero, eval₂_C, RingHom.id_apply] at constant
      rw [homogeneousComponent_zero, constant, C_0]
      exact zero_mem _
    · exact ideal_mem_of_mvpoly_ring_hom_lem M₀ hM hi h hy hk (homogeneousComponent_isHomogeneous k G) (parts.1 hG k)

theorem aux_lem_29294 (M₀ : M ≠ 0) (hM : aux_sym_408 g ∣ M) : matrixComplexDef_8 g M := by
  intro τ h L _ _ i y hy root
  have hy' := of_ring_hom_complex_lem_19 M₀ (aux_sym_909 hM) h hy
  refine ⟨?_, fun s => ?_⟩
  · obtain ⟨ζ, -, -, hi, -⟩ := aux_lem_11782 M₀ i i root
    exact ideal_ring_hom_eq_of_number_field_lem M₀ hM hi h hy'
  obtain ⟨ζ, n, hn, hi, hs⟩ := aux_lem_11782 M₀ i s root
  obtain ⟨W, hW, conjugate⟩ := aux_exists_lem_165
    (Nat.le_of_dvd (Nat.pos_of_ne_zero M₀) ((Dvd.intro _ rfl).trans hM)) (aux_sym_909 hM) hi hs h hy'
  obtain ⟨σ, ε, unit, -, -, twist⟩ := aux_lem_25526 (g := g) M₀ (aux_sym_909 hM) hn
  have e (z) : matrixComplexDef_127 M n W z = fun c => ε c * aux_sym_3667 M W z (σ c) := funext fun c => twist W z c hW
  obtain ⟨κ, aux_sym_6518, hκ⟩ := conjugate
  refine ⟨W, σ, ε, κ, hW, fun c => Complex.norm_eq_one_of_pow_eq_one (unit c) M₀, Ideal.ext fun G => ?_,
    (e 0).symm.trans hκ⟩
  rw [eval_iff_of_mvpoly_ring_hom_lem_2, eval_iff_of_number_field_mvpoly_lem_2 M₀ hM hn hi hs h hW hy' ⟨κ, aux_sym_6518, hκ⟩]
  simp only [e]
  exact (ring_hom_complex_iff_of_mvpoly_lem s (fun z c => ε c * aux_sym_3667 M W z (σ c)) G).symm

end AuxNs4304
