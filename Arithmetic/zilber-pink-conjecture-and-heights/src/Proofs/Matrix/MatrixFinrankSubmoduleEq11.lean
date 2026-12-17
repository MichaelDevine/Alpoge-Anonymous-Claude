import Proofs.Matrix.MatrixSubmoduleLinearMap118

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_10200
open Matrix Complex aux_sym_9078 aux_sym_2832.aux_sym_6390 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {𝔩 : Lie (g + r)} {𝔥 : Lie g} {B : Submodule ℚ (aux_sym_8656 g r ℚ)} {L : Sub r} {T T' : aux_sym_3628 (g + r)}
variable (l1 : AuxNs382) (m1 : auxDef_11792) (aux_sym_3185 : auxDef_11251) (hT : T ∈ aux_sym_10858 g r)
include l1 m1 aux_sym_3185 hT

theorem aux_eq_lem_13396 (aux_sym_2344 : aux_sym_5162) (hd : AuxStruct77 𝔩 𝔥 B L) (hn : aux_sym_5787 𝔩 T) :
    2 * aux_sym_5355 𝔩 T = 2 * aux_sym_9078.aux_sym_5355 𝔥 (aux_sym_358 T) + finrank ℚ B + 2 * finrank ℚ L := by
  have h := aux_lem_32937 l1 m1 aux_sym_3185 hT hd hn
  have ge := aux_lem_4982 (aux_sym_3185 g r T hT).1
  obtain ⟨aux_sym_4350, h_step_32140, -⟩ := (l1 g).1 (aux_sym_358 T) hT.2
  have aux_sym_5420 : ∀ a, a ∈ aux_sym_19 (aux_sym_358 T) ↔ aux_sym_822 (aux_sym_358 T) * a + a * aux_sym_822 (aux_sym_358 T) = 0 := fun a => .rfl
  have aux_sym_5896 : ∀ a, aux_sym_822 (aux_sym_358 T) * a - a * aux_sym_822 (aux_sym_358 T) ∈ aux_sym_19 (aux_sym_358 T) := fun a => (aux_sym_5420 _).2 (by
    rw [mul_sub, sub_mul, ← mul_assoc, aux_sym_4350, mul_assoc a, aux_sym_4350]; noncomm_ring)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (↥(aux_sym_4713 𝔥 ⊓ aux_sym_19 (aux_sym_358 T)) × aux_sym_9204 ℝ B × aux_sym_9204 ℂ L) →ₗ[ℝ] aux_sym_3628 (g + r),
      ∀ x, Φ x = aux_sym_4258 T (aux_sym_241 0 (aux_sym_267 x.1.1) (aux_sym_267 x.2.1.1) x.2.2.1) :=
    ⟨⟨⟨fun x => aux_sym_4258 T (aux_sym_241 0 (aux_sym_267 x.1.1) (aux_sym_267 x.2.1.1) x.2.2.1), fun x y => by
      rw [← map_add, aux_sym_7463 _ _ _ _ _ _ _ _ m1, add_zero]; congr 2 <;> ext <;> simp [aux_sym_267]⟩, fun t x => by
      rw [RingHom.id_apply, ← Complex.coe_smul, ← map_smul, aux_sym_7385 _ _ _ _ _ m1, mul_zero]
      refine congrArg (aux_sym_4258 T) ?_
      congr 1 <;> ext <;> simp [aux_sym_267]⟩, fun _ => rfl⟩
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun ⟨⟨a, a1, a2⟩, ⟨b, hb⟩, ⟨S, hS⟩⟩ e => by
    have e1 := (ge _).2 ((hΦ _).symm.trans e)
    have aux_sym_6198 := aux_lem_26271 h.1.2.1 a1
    obtain rfl : a = 0 := by
      obtain ⟨X, Y, e2⟩ := eq_of_complex_lem_900 l1 m1 aux_sym_3185 hT 0 aux_sym_6198 (aux_sym_267 b) S
      obtain ⟨X', Y', aux_sym_7858⟩ := eq_of_complex_lem_900 l1 m1 aux_sym_3185 hT 0 (aux_lem_4959 h_step_32140 aux_sym_6198) X Y
      rw [e2, aux_sym_7858, aux_sym_7385 _ _ _ _ _ m1, aux_lem_4175 _ _ _ _ _ _ _ _ m1] at e1
      have aux_sym_755 : aux_sym_822 (aux_sym_358 T) * a - a * aux_sym_822 (aux_sym_358 T) = 0 := by
        ext i j
        simpa [aux_sym_267, -ofReal_sub, -Matrix.sub_apply] using congrArg (fun M => (M i j).im) e1.2.1
      have aux_sym_6595 : (2 : ℝ) • (aux_sym_822 (aux_sym_358 T) * (aux_sym_822 (aux_sym_358 T) * a)) = 0 := by
        rw [two_smul, ← mul_add, ← mul_zero (aux_sym_822 (aux_sym_358 T)), ← (aux_sym_5420 a).1 a2, ← sub_eq_zero.1 aux_sym_755]
      simpa [← mul_assoc, aux_sym_4350] using aux_sym_6595
    have k : ∀ (b : aux_sym_8656 g r ℂ) (S : AuxNs4330 r ℂ), ⁅aux_sym_8744 T, aux_sym_241 0 0 b S⁆ = aux_sym_241 0 0 (aux_sym_267 (aux_sym_822 (aux_sym_358 T)) * b - I • b)
        (aux_sym_6869 (I • aux_sym_267 (aux_sym_4028 T) - aux_sym_267 (aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T)) b - (2 * I) • S) := fun b S => by
      rw [(aux_sym_3185 g r T hT).2.2.1, aux_lem_16282 _ _ _ _ _ _ m1 (a := aux_sym_267 _) (aux_lem_22712 ofRealHom h_step_32140) aux_lem_26010]; simp
    simp only [matrix_eq_zero_lem_5, k, aux_sym_7385 _ _ _ _ _ m1, aux_lem_4175 _ _ _ _ _ _ _ _ m1] at e1
    obtain rfl : b = 0 := by
      have e2 := e1.2.2.1
      rw [Matrix.mul_sub, Matrix.mul_smul, ← aux_lem_7235, ← aux_lem_7235, ← Matrix.mul_assoc, aux_sym_4350] at e2
      ext i j
      have := congrArg (fun M => (M i j).re) e2
      simp [aux_sym_267] at this
      show b i j = 0
      linarith
    obtain rfl : S = 0 := by
      have e2 := e1.2.2.2
      simp only [matrix_eq_zero_lem_5, Matrix.mul_zero, smul_zero, sub_zero, aux_eq_zero_lem_1303, zero_sub] at e2
      ext i j
      have aux_sym_7858 : -(2 * I * -(2 * I * S i j)) = 2 * I * -(2 * I * S i j) := congrFun (congrFun e2 i) j
      show S i j = 0
      linear_combination (-1 / 8 : ℂ) * aux_sym_7858 + S i j * I_mul_I
    rfl
  have p1 : ∀ a ∈ aux_sym_4713 𝔥, a ∈ aux_sym_19 (aux_sym_358 T) → ∀ b ∈ aux_sym_9204 ℝ B, ∀ S ∈ aux_sym_9204 ℂ L, aux_sym_4258 T (aux_sym_241 0 (aux_sym_267 a) (aux_sym_267 b) S) ∈ LinearMap.range Φ :=
    fun a a1 a2 b hb S hS => ⟨(⟨a, a1, a2⟩, ⟨b, hb⟩, ⟨S, hS⟩), hΦ _⟩
  have p2 : ∀ a (b : aux_sym_8656 g r ℂ) (S : AuxNs4330 r ℂ), a ∈ aux_sym_19 (aux_sym_358 T) → aux_sym_241 0 (aux_sym_267 a) b S ∈ aux_sym_13 𝔩 → aux_sym_4258 T (aux_sym_241 0 (aux_sym_267 a) b S) ∈ LinearMap.range Φ :=
    fun a b S a2 hm => by
      obtain ⟨a1, hb, hS⟩ := hd.aux_sym_135.1 hm
      obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_lem_30934 hb
      convert sub_mem (p1 a a1 a2 _ aux_sym_8407 S hS) (p1 0 (zero_mem _) (zero_mem _) _ (h.aux_decl_404 aux_sym_6691) _
        (aux_lem_25085.2 ⟨h.aux_decl_460 aux_sym_6691, h.aux_sym_8152 l1 hT aux_sym_6691⟩)) using 1
      have e := (ge (aux_sym_241 0 (aux_sym_267 0) (aux_sym_267 (b.map im)) 0)).1
      rw [aux_sym_4242 l1 m1 aux_sym_3185 hT aux_lem_26010, ← map_smul, aux_sym_7385 _ _ _ _ _ m1, ← sub_eq_zero, ← map_sub] at e
      rw [← sub_eq_zero, ← e, ← map_sub, ← map_sub]
      simp only [aux_lem_32800 _ _ _ _ _ _ _ _ m1, matrix_eq_zero_lem_5, Matrix.mul_zero, Matrix.zero_mul, sub_zero, smul_zero, sub_self,
        mul_zero, sub_sub_cancel]
      clear * -
      congr 2
      ext i j
      simp [aux_sym_267, Complex.ext_iff]
      ring
  have aux_sym_5923 : LinearMap.range Φ = (aux_sym_5617 𝔩 T).restrictScalars ℝ := by
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, rfl⟩
      exact hΦ x ▸ mem_of_matrix_submodule_lem_15 (U := 𝔩.toSubmodule) (V := aux_sym_5617 𝔩 T) (aux_sym_4258 T) (fun A hA => Submodule.subset_span ⟨A, hA, rfl⟩)
        (hd.aux_sym_135.2 ⟨x.1.2.1, complex_of_matrix_lem_11 x.2.1.2, x.2.2.2⟩)
    refine one_smul ℂ x ▸ (?_ : ∀ t : ℂ, t • x ∈ LinearMap.range Φ) 1
    induction hx using Submodule.span_induction with
    | zero => simp
    | add x y _ _ a b => exact fun t => smul_add t x y ▸ add_mem (a t) (b t)
    | smul s x _ a => exact fun t => smul_smul t s x ▸ a (t * s)
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have c1 : ⁅aux_sym_8744 T, toC A⁆ ∈ aux_sym_13 𝔩 := hn.2.2 A hA
      have c2 : ⁅aux_sym_8744 T, ⁅aux_sym_8744 T, toC A⁆⁆ ∈ aux_sym_13 𝔩 := mem_of_matrix_submodule_lem_15 (U := 𝔩.toSubmodule) (LieAlgebra.ad ℂ _ (aux_sym_8744 T)) hn.2.2 c1
      have e1 := (ge (toC A)).1
      have e2 := (ge ⁅aux_sym_8744 T, toC A⁆).1
      rw [e1] at e2
      obtain ⟨c, a, v, S, aux_sym_6198, -, eA⟩ := (aux_iff_lem_698 m1).1 (hn.2.1 A hA)
      obtain ⟨X, Y, aux_sym_7858⟩ := eq_of_complex_lem_900 l1 m1 aux_sym_3185 hT c (a := toR a) (aux_lem_22712 (Rat.castHom ℝ) aux_sym_6198) (aux_sym_267 (aux_sym_4062 v)) (aux_sym_267 (aux_sym_4062 S))
      obtain ⟨X', Y', aux_sym_755⟩ := eq_of_complex_lem_900 l1 m1 aux_sym_3185 hT 0 (aux_lem_4959 h_step_32140 (b := toR a) (aux_lem_22712 (Rat.castHom ℝ) aux_sym_6198)) X Y
      rw [← complex_eq_lem_538, ← eA] at aux_sym_7858
      rw [aux_sym_7858] at c1 c2 e1 e2
      rw [aux_sym_755] at c2 e2
      intro t
      convert add_mem (Submodule.smul_mem _ (-t.im / 2) (p2 _ _ _ (aux_sym_5896 _) c1))
        (Submodule.smul_mem _ (-t.re / 4) (p2 _ _ _ (aux_sym_5896 _) c2)) using 1
      rw [e1, e2, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
      congr 1
      push_cast
      linear_combination (t.re : ℂ) * I_mul_I - re_add_im t
  have f := LinearMap.finrank_range_of_inj inj
  have f2 : ∀ {k : Type} [Fintype k] (W : Submodule ℂ (Matrix k k ℂ)), finrank ℝ W = 2 * finrank ℂ W :=
    fun W => by rw [← finrank_mul_finrank ℝ ℂ W, finrank_real_complex]
  rw [aux_sym_5923, finrank_prod, finrank_prod, f2 (aux_sym_9204 ℂ L), finrank_eq_lem_17, finrank_eq_lem_17, ((aux_sym_2344 g (aux_sym_358 T) hT.2).2.2.2 𝔥 h.1).2.2.2] at f
  exact ((f2 (aux_sym_5617 𝔩 T)).symm.trans f).trans (add_assoc _ _ _).symm

omit hT in
theorem aux_sym_8434 (aux_sym_3490 : aux_sym_1764) (aux_sym_2344 : aux_sym_5162) (aux_sym_1112 : auxDef_12460) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_4723 : auxDef_8349) : finrankComplexDef_5 := by
  intro g r T hT
  obtain ⟨ad, least, -⟩ := (aux_sym_8362 g r).2.2 T hT
  have aux_sym_4326 : ∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, auxDef_2505 A) → aux_sym_237 g r ∈ 𝔩.normalizer → AuxStruct77 𝔩 (aux_decl_421 𝔩) (aux_decl_233 𝔩) (aux_decl_287 𝔩) ∧
      AuxNs2322 (aux_decl_421 𝔩) (aux_decl_233 𝔩) (aux_decl_287 𝔩) ∧ mk false (aux_decl_421 𝔩) (aux_decl_233 𝔩) (aux_decl_287 𝔩) ≤ 𝔩 ∧
      (aux_sym_237 g r ∈ 𝔩 → 𝔩 = mk true (aux_decl_421 𝔩) (aux_decl_233 𝔩) (aux_decl_287 𝔩)) := fun 𝔩 hp hw => by
    have hd : AuxStruct77 𝔩 (aux_decl_421 𝔩) (aux_decl_233 𝔩) (aux_decl_287 𝔩) := fun a v S => ⟨fun h => (aux_sym_6678 m1 hp hw h).imp_left (aux_iff_lem_178 m1 hp).2,
      fun h => aux_sym_7224 m1 ((aux_iff_lem_178 m1 hp).1 h.1) h.2.1 h.2.2⟩
    have sp : auxDef_7669 (aux_decl_421 𝔩) := fun a ha => (aux_lem_8514 m1 (hp _ ((aux_iff_lem_178 m1 hp).1 ha))).1
    have k := fun a (ha : a ∈ aux_decl_421 𝔩) v (aux_sym_6589 : v ∈ aux_decl_233 𝔩) v' (hv' : v' ∈ aux_decl_233 𝔩) => (hd _ _ _).1
      (aux_lem_16282 _ _ _ _ _ _ m1 (sp a ha) aux_lem_26010 ▸ 𝔩.lie_mem ((hd a v 0).2 ⟨ha, aux_sym_6589, zero_mem _⟩) ((aux_iff_lem_2098 m1).1 hv'))
    have ht : AuxNs2322 (aux_decl_421 𝔩) (aux_decl_233 𝔩) (aux_decl_287 𝔩) := ⟨sp, fun S hS => (aux_lem_8514 m1 (hp _ ((aux_iff_lem_1600 m1).1 hS))).2,
      fun a ha v aux_sym_6589 => by simpa using (k a ha 0 (zero_mem _) v aux_sym_6589).2.1,
      fun v aux_sym_6589 v' hv' => by simpa using (k 0 (zero_mem _) v aux_sym_6589 v' hv').2.2⟩
    refine ⟨hd, ht, fun A hA => ?_, fun w => LieSubalgebra.ext _ _ fun A => ?_⟩
    · obtain ⟨c, hc, a, ha, v, aux_sym_6589, S, hS, rfl⟩ := (((m1 g r).2.2.2 _ _ _ _ ht).1 A).1 hA
      exact hc rfl ▸ (hd a v S).2 ⟨ha, aux_sym_6589, hS⟩
    have sh : ∀ c a v S, aux_sym_241 c a v S ∈ 𝔩 ↔ aux_sym_241 0 a v S ∈ 𝔩 := fun c a v S => by
      have := 𝔩.toSubmodule.sub_mem_iff_left (x := aux_sym_241 c a v S) (𝔩.smul_mem c w)
      rw [aux_sym_237, aux_sym_7385 _ _ _ _ _ m1, aux_lem_32800 _ _ _ _ _ _ _ _ m1] at this
      simpa using this.symm
    rw [((m1 g r).2.2.2 _ _ _ _ ht).1]
    refine ⟨fun hA => ?_, fun ⟨c, _, a, ha, v, aux_sym_6589, S, hS, e⟩ => e ▸ (sh c a v S).2 ((hd a v S).2 ⟨ha, aux_sym_6589, hS⟩)⟩
    obtain ⟨c, a, v, S, -, -, rfl⟩ := (aux_iff_lem_698 m1).1 (hp A hA)
    obtain ⟨ha, aux_sym_6589, hS⟩ := (hd a v S).1 ((sh c a v S).1 hA)
    exact ⟨c, nofun, a, ha, v, aux_sym_6589, S, hS, rfl⟩
  refine ⟨?_, fun 𝔥 B L ht => ⟨complex_lem_94 m1 aux_sym_3185 hT ht, aux_lem_32937 l1 m1 aux_sym_3185 hT (aux_mem_lem_1828 m1 _ ht).1, aux_lem_15024 l1 m1 aux_sym_3185 hT ht⟩,
    fun 𝔩 hp hw => ?_, fun w => ?_⟩
  · obtain ⟨ψ, hψ⟩ := (LinearMap.toSpanSingleton ℚ ℝ 1).exists_leftInverse_of_injective
      (LinearMap.ker_toSpanSingleton ℚ one_ne_zero)
    have aux_sym_11010 : ψ 1 = 1 := by simpa using LinearMap.congr_fun hψ 1
    obtain ⟨v, S, h⟩ : ∃ v S, aux_sym_241 1 0 v S ∈ aux_decl_364 T := by
      have h := (linear_map_iff_of_matrix_lem (U := (aux_decl_364 T).toSubmodule)).1 ad.2.2 (ψ ∘ₗ imLm.restrictScalars ℚ)
      rw [(aux_sym_3185 g r T hT).2.2.1] at h
      have h' := (congrArg (· ∈ aux_decl_364 T) (aux_eq_lem_12282 (ψ ∘ₗ imLm.restrictScalars ℚ).toAddMonoidHom _ _ _ _)).mp h
      rw [show (ψ ∘ₗ imLm.restrictScalars ℚ).toAddMonoidHom I = 1 from aux_sym_11010,
        show (aux_sym_267 (aux_sym_822 (aux_sym_358 T))).map (ψ ∘ₗ imLm.restrictScalars ℚ).toAddMonoidHom = 0 from
          Matrix.ext fun _ _ => map_zero ψ] at h'
      exact ⟨_, _, h'⟩
    have hs := (aux_lem_8514 m1 (ad.2.1 _ h)).2.smul (-(2 : ℚ)⁻¹)
    have u : ∀ T : aux_sym_3628 (g + r), aux_sym_2974 ⊥ T = aux_decl_364 T := fun T => sup_eq_left.2 fun A hA => by
      obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 ⊥ A).1 hA
      rw [(Submodule.mem_bot ℚ).1 hS, aux_eq_zero_lem_727 m1]
      exact zero_mem _
    have aux_sym_4629 := (aux_sym_4723 g r _ (aux_lem_23128 aux_sym_1112 (one_mem _) (-v) hs)).2.2.1 ⊥ T hT
    rw [u, u] at aux_sym_4629
    refine ⟨-v, _, hs, ?_⟩
    convert (aux_sym_4629 _).1 h using 1
    rw [aux_lem_6682 aux_sym_1112 (one_mem _) (-v) hs, aux_sym_237]
    clear * -
    simp [aux_eq_lem_16168, aux_eq_zero_lem_964, smul_smul]
  · obtain ⟨hd, ht, h1, h2⟩ := aux_sym_4326 𝔩 hp hw
    refine ⟨ht, h1, h2, fun hn => ?_⟩
    have h := aux_lem_32937 l1 m1 aux_sym_3185 hT hd hn
    exact ⟨aux_lem_15024 l1 m1 aux_sym_3185 hT ht h, Set.ext fun T' => and_congr_right (complex_iff_lem_58 l1 m1 aux_sym_3185 hT hd ht h),
      aux_eq_lem_13396 l1 m1 aux_sym_3185 hT aux_sym_2344 hd hn⟩
  · obtain ⟨hd, ht, -, h2⟩ := aux_sym_4326 (aux_decl_364 T) ad.2.1 ((aux_decl_364 T).le_normalizer w)
    obtain ⟨a, b⟩ := (complex_lem_94 m1 aux_sym_3185 hT ht).1 (h2 w ▸ ad)
    obtain ⟨c, d⟩ := (aux_sym_3490 g).2.2.2.2 (aux_sym_358 T) hT.2
    have le := d _ a.2.2
    have ht' : AuxNs2322 (aux_sym_9078.aux_decl_364 (aux_sym_358 T)) (aux_decl_233 (aux_decl_364 T)) (aux_decl_287 (aux_decl_364 T)) := ⟨c.2.1, ht.2.1, fun x hx => ht.2.2.1 x (le hx), ht.2.2.2⟩
    exact le_antisymm (fun x hx => (((aux_mem_lem_1828 m1 _ ht').1 x 0 0).1 (least _ ((complex_lem_94 m1 aux_sym_3185 hT ht').2 ⟨c, b⟩).2.2
      ((hd x 0 0).2 ⟨hx, zero_mem _, zero_mem _⟩))).1) le

end aux_sym_2832.aux_sym_10200
