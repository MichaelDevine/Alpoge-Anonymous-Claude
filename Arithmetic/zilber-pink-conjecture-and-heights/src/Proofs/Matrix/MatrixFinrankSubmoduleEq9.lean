import Proofs.Matrix.MatrixFinrankSubmodule20
import Proofs.Matrix.MatrixRingHomComplex21
set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.G
open Matrix Complex aux_sym_9078
open aux_sym_9078.AuxNs6879 (auxDef_12410 L aux_sym_8373 aux_sym_10006 aux_sym_5246 aux_sym_1455 aux_sym_8878 AuxNs2517 aux_sym_7414 aux_sym_7755 aux_decl_24 aux_sym_9701 aux_sym_7331 aux_sym_1357 aux_iff_lem_1224 aux_iff_lem_1830 aux_sym_3970 iff_of_ring_hom_complex_lem_5 aux_sym_10453 aux_sym_5701 aux_sym_6889 aux_sym_2387 aux_lem_30516)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : aux_sym_3628 (g + r)} {u : ℕ → AuxNs196 (g + r) ℤ}
variable {B : Submodule ℚ (aux_sym_8656 g r ℚ)} {L₀ 𝔲 : Sub r}

theorem aux_eq_lem_10838 (c : ℚ) (a : AuxNs196 g ℚ) (v : aux_sym_8656 g r ℚ) (S : AuxNs4330 r ℚ) :
    aux_sym_7098 (aux_decl_38 (aux_sym_241 c a v S)) = AuxNs6879.aux_sym_2639 (J (Fin g) ℤ) c (aux_decl_38 a) (aux_decl_38 v) (aux_decl_38 S) := by
  have : aux_sym_7098 (aux_sym_241 c a v S) = fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℚ)) 0)
      (fromBlocks (-c • 1) S 0 (c • 1)) := by rw [aux_sym_241, aux_sym_7739, aux_eq_lem_13265]
  refine (congrArg aux_decl_38 this).trans ?_
  rw [AuxNs6879.aux_sym_2639, ← aux_eq_lem_3390]
  ext (i | i | i) (j | j | j) <;> simp [aux_decl_38, mul_apply, one_apply, apply_ite (Rat.cast : ℚ → ℂ)]
theorem of_complex_lem_144 {X : ℕ → AuxNs196 (g + r) ℂ} (h : aux_sym_5701 fun K => aux_sym_7098 (X K)) : aux_sym_5701 X := by
  have := h.aux_sym_10448 (fun i _ => (aux_sym_7858 g r).symm i) fun _ j => (aux_sym_7858 g r).symm j
  simp only [aux_sym_7098, submatrix_apply, Equiv.apply_symm_apply] at this; exact this
theorem aux_lem_2713 (c : ℚ) {a : ℕ → AuxNs196 g ℚ} {v : ℕ → aux_sym_8656 g r ℚ} {S : ℕ → AuxNs4330 r ℚ} (h1 : aux_sym_5701 fun K => aux_decl_38 (a K))
    (h2 : aux_sym_5701 fun K => aux_decl_38 (v K)) (h3 : aux_sym_5701 fun K => aux_decl_38 (S K)) : aux_sym_5701 fun K => aux_decl_38 (aux_sym_241 c (a K) (v K) (S K)) := by
  have := (AuxNs6879.of_matrix_complex_lem_23 h1 h2 (h2.T.mul (AuxNs6879.aux_sym_8341 fun _ => J (Fin g) ℤ)).aux_sym_191 h3).add
    (of_matrix_lem_156 (fromBlocks 0 0 0 (fromBlocks ((-c - 1) • 1) 0 0 ((c - 1) • 1))))
  refine of_complex_lem_144 ((congrArg aux_sym_5701 (funext fun K => ?_)).mpr this)
  rw [aux_eq_lem_10838, AuxNs6879.aux_sym_2639]
  generalize -((aux_decl_38 (v K))ᵀ * aux_sym_9701 (J (Fin g) ℤ)) = q
  ext (i | i | i) (j | j | j) <;> simp [aux_sym_1455, aux_decl_38, one_apply, apply_ite (Rat.cast : ℚ → ℂ)] <;> split_ifs <;> simp
theorem aux_eq_lem_8003 {R : Type} [Ring R] {P E A G E' d : R} (h : G * E' = A * G) :
    P * E - A * P = (P - G * d) * E - A * (P - G * d) + G * (d * E - E' * d) := by
  rw [mul_sub G, ← mul_assoc G E', h]; noncomm_ring
theorem aux_sym_8482 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_3490 : aux_sym_1764) (aux_sym_5655 : AuxNs5713) (aux_sym_421 : aux_sym_7320.AuxNs6370) (aux_sym_4629 : finrankDef_51) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (hF : auxDef_11671)
    (aux_sym_8407 : aux_sym_10729) (m : RingHomComplexStruct2 σ T T' u) (s : AuxStruct242 𝔲 T B L₀) : ∃ β B', aux_decl_405 β ∧ aux_sym_358 (complexDef_601 β T') = aux_sym_358 T' ∧ AuxStruct242 𝔲 (complexDef_601 β T') B' L₀ ∧
      Module.finrank ℚ B' = Module.finrank ℚ B ∧ AuxNs5964 (fun K => aux_decl_38 β * aux_sym_9701 (u K)) (aux_sym_216 (mk true (aux_sym_9078.aux_decl_364 (aux_sym_358 T)) B L₀))
        (aux_sym_216 (mk true (aux_sym_9078.aux_decl_364 (aux_sym_358 T')) B' L₀)) := by
  obtain ⟨b₀, c₀, B', 𝒯, b, c, d, h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256, h_step_42554, h_step_11541, h12⟩ := AuxNs6879.aux_sym_8482 (aux_sym_3970 l1 m.pure.src)
    (aux_sym_3970 l1 m.pure.tgt) (aux_decl_476 hF m.pure.src) (aux_decl_476 hF m.pure.tgt) (aux_sym_4537 aux_sym_8407 m) ((aux_sym_9946 g r).1 _ m.src).2.1
    ((aux_sym_9946 g r).1 _ m.tgt).2.1 (by rw [AuxNs6879.aux_eq_lem_14722]; exact ((l1 g).1 _ m.pure.src).2.2.1) AuxNs6879.aux_sym_9508.symm s.1.2.1 s.1.2.2.2
    (fun x hx => by
      have := ((aux_sym_3490 g).2.2.2.2 _ m.pure.src).1.2.2
      generalize aux_sym_822 (aux_sym_358 T) = Y at this
      induction this using Submodule.span_induction with
      | mem y hy => obtain ⟨y, hy, rfl⟩ := hy; exact Submodule.subset_span ⟨_, s.1.2.2.1 y hy x hx, AuxNs6879.aux_eq_lem_11842 _ _⟩
      | zero => rw [Matrix.zero_mul]; exact zero_mem _
      | add x y _ _ p q => rw [Matrix.add_mul]; exact add_mem p q
      | smul t x _ p => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ p) s.2.2.1 s.2.2.2
  obtain ⟨-, a2, a3, aux_sym_6438⟩ := aux_eq_lem_13894 aux_sym_1247 aux_sym_9946 m.tgt (one_mem _) b₀ h1
  rw [((aux_sym_1247 g).2.2.1 _).1] at a2
  rw [aux_eq_lem_8533, Matrix.one_mul] at a3 aux_sym_6438
  have t' : AuxNs2322 (aux_sym_9078.aux_decl_364 (aux_sym_358 T')) B' L₀ := ⟨((aux_sym_3490 g).2.2.2.2 _ m.pure.tgt).1.2.1, s.1.2.1,
    fun a ha => h4 a (aux_eq_lem_9072 aux_sym_3490 m.pure.tgt h3 a ha), h5⟩
  refine ⟨_, B', aux_lem_5814 aux_sym_1112 b₀ h1, a2, ⟨a2.symm ▸ t', s.2.1, ?_, aux_sym_6438.symm ▸ h7⟩, h2, fun A hA => ?_⟩
  · rw [aux_lem_7522 (a3.trans (show _ = aux_sym_267 (aux_sym_4028 T' + aux_sym_4062 b₀) by ext; simp [aux_sym_267, aux_sym_4062, aux_decl_38]))]; exact aux_sym_10106
  obtain ⟨t, a, ha, x, hx, S, hS, rfl⟩ := (aux_iff_lem_1294 m1 s.1).1 hA
  obtain ⟨a', p1, p2, aux_sym_838⟩ := aux_lem_8985 aux_sym_3490 aux_sym_5655 aux_sym_421 aux_sym_4629 m.pure a ha
  obtain ⟨x', k, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := h12 x hx
  have c1 := fun K => aux_lem_29508 aux_sym_1112 (b K) (c K) t (t'.1 _ (aux_sym_10098 (p1 K))) (x' K) ((k K : ℚ) • S)
  have c2 : ∀ K, aux_sym_175 1 (b K) (c K) * aux_sym_175 1 (-b K) (-c K) = 1 := fun K => by
    rw [(((aux_sym_1112 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((aux_sym_1112 g r).1 ℚ).2.1]; simp [aux_sym_6869]
  have n1 : ∀ {a b : Type} (X : Matrix a b ℚ), aux_decl_38 (-X) = -aux_decl_38 X := fun X => by ext; simp [aux_decl_38]
  have aux_sym_8675 : ∀ {b : ℕ → aux_sym_8656 g r ℚ} {c : ℕ → AuxNs4330 r ℚ}, (aux_sym_5701 fun K => aux_decl_38 (b K)) → (aux_sym_5701 fun K => aux_decl_38 (c K)) →
      aux_sym_5701 fun K => aux_decl_38 (aux_sym_175 1 (b K) (c K)) := fun p q => of_complex_lem_144 (by simp only [aux_eq_lem_7818]; exact AuxNs6879.of_matrix_complex_lem_80 (of_matrix_lem_156 1) p q)
  have aux_sym_5053 := ((aux_sym_8675 h_step_256 h_step_42554).mul (aux_lem_2713 t p2 aux_sym_1492 (S := fun K => (k K : ℚ) • S)
    (by simp only [aux_eq_lem_5473, Rat.cast_intCast]; exact (of_matrix_lem_156 S).aux_sym_128 k))).mul
      (aux_sym_8675 (b := fun K => -b K) (c := fun K => -c K) (by simp only [n1]; exact h_step_256.aux_sym_191) (by simp only [n1]; exact h_step_42554.aux_sym_191))
  simp only [← aux_eq_lem_12289, c1] at aux_sym_5053
  simp only [mul_assoc, c2, mul_one] at aux_sym_5053
  have aux_sym_1303 := fun K => t'.2.2.1 _ (aux_sym_10098 (p1 K)) _ (h_step_21241 K).1
  refine ⟨_, fun K => (aux_iff_lem_1294 m1 t').2 ⟨t, _, p1 K, _, add_mem (sub_mem (aux_sym_1323 K) (aux_sym_1303 K)) (B'.smul_mem t (h_step_21241 K).1), _,
    add_mem (sub_mem (add_mem (L₀.smul_mem _ hS) (t'.2.2.2 _ (h_step_21241 K).1 _ (aux_sym_1323 K)))
      (L₀.smul_mem _ (t'.2.2.2 _ (h_step_21241 K).1 _ (aux_sym_1303 K))))
      (L₀.smul_mem _ (h_step_21241 K).2), rfl⟩, aux_sym_5053, ?_⟩
  have aux_sym_10280 : aux_sym_10453 fun K => aux_decl_38 (aux_sym_175 1 b₀ c₀) * aux_sym_9701 (u K) - aux_decl_38 (aux_sym_175 1 (b K) (c K)) * reindex (aux_sym_7858 g r) (aux_sym_7858 g r) (aux_sym_9701 (d K)) :=
    of_complex_lem_935 (h_step_11541.congr fun K _ => (eq_of_complex_lem_740 _ _ _ _).trans (by
      rw [aux_eq_lem_7818, aux_eq_lem_7818, aux_eq_lem_13265, aux_eq_lem_8533]; rfl))
  have E2 : aux_sym_10453 fun K => reindex (aux_sym_7858 g r) (aux_sym_7858 g r) (aux_sym_9701 (d K)) * aux_decl_38 (aux_sym_241 t a x S) -
      aux_decl_38 (aux_sym_241 t (a' K) (x' K) ((k K : ℚ) • S)) * reindex (aux_sym_7858 g r) (aux_sym_7858 g r) (aux_sym_9701 (d K)) :=
    of_complex_lem_935 ((aux_sym_4257 t (aux_decl_38 a) (fun K => aux_decl_38 (a' K)) (aux_decl_38 S) (by simp only [← aux_eq_lem_10275]; exact aux_sym_838)).congr fun K _ =>
      (eq_of_complex_lem_740 _ _ _ _).trans (by rw [aux_eq_lem_10838, aux_eq_lem_10838, aux_eq_lem_13265, aux_eq_lem_5473, Rat.cast_intCast]; rfl))
  refine (((aux_sym_10280.mul (of_matrix_lem_156 (aux_sym_241 t a x S))).aux_sym_60 (aux_sym_5053.aux_lem_33492 aux_sym_10280)).add ((aux_sym_8675 h_step_256 h_step_42554).aux_lem_33492 E2)).congr fun K _ => ?_
  have := congrArg aux_decl_38 (c1 K)
  rw [aux_eq_lem_12289, aux_eq_lem_12289] at this
  exact aux_eq_lem_8003 this
theorem aux_lem_10681 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_3490 : aux_sym_1764) (aux_sym_5655 : AuxNs5713) (aux_sym_6849 : aux_sym_11004) (g1 : auxDef_7294) (aux_sym_421 : aux_sym_7320.AuxNs6370) (aux_sym_4629 : finrankDef_51) (m1 : auxDef_11792)
    (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_4723 : auxDef_8349) (aux_sym_6905 : finrankComplexDef_5) (hF : auxDef_11671) (aux_sym_8407 : aux_sym_10729) (ga : auxDef_5661) (g2 : auxDef_7251)
    (aux_sym_8244 : matrixRingHomComplexDef_8) : auxDef_2911 := by
  intro g r
  have main : ∀ σ (T T' : aux_sym_3628 (g + r)) u (𝔲 : Sub r), RingHomComplexStruct2 σ T T' u → (∀ S ∈ 𝔲, S.IsSymm) →
      aux_sym_5355 (aux_sym_2974 𝔲 T') T' ≤ aux_sym_5355 (aux_sym_2974 𝔲 T) T ∧ (aux_sym_5355 (aux_sym_2974 𝔲 T) T ≤ aux_sym_5355 (aux_sym_2974 𝔲 T') T' →
        AuxNs5964 (fun K => aux_sym_9701 (u K)) (aux_sym_216 (aux_sym_2974 𝔲 T)) (aux_sym_216 (aux_sym_2974 𝔲 T'))) := fun σ T T' u 𝔲 m hu => by
    have mv : ∀ {α X}, aux_decl_405 α → X ∈ aux_sym_10858 g r → complexDef_601 α X ∈ aux_sym_10858 g r ∧ aux_sym_5355 (aux_sym_2974 𝔲 (complexDef_601 α X)) (complexDef_601 α X) = aux_sym_5355 (aux_sym_2974 𝔲 X) X ∧
        (∀ A ∈ aux_sym_216 (aux_sym_2974 𝔲 X), α * A * α⁻¹ ∈ aux_sym_216 (aux_sym_2974 𝔲 (complexDef_601 α X))) ∧
        ∀ A ∈ aux_sym_216 (aux_sym_2974 𝔲 (complexDef_601 α X)), α⁻¹ * A * α ∈ aux_sym_216 (aux_sym_2974 𝔲 X) := fun {α X} p q => by
      obtain ⟨c0, -, c1, c2⟩ := aux_sym_4723 g r α p
      have a := ((aux_sym_3185 g r X q).2.2.2 α p).1
      have i := nonsing_inv_nonsing_inv α (SymplecticGroup.symplectic_det p.1)
      refine ⟨a, ((c2 _ _ (c1 𝔲 X q)).2.2 X q).2.2.2, fun A h => (c2 _ _ (c1 𝔲 X q)).2.1 A h
        (((aux_sym_8362 g r).2.2 X q).2.2.2.2.2 𝔲 hu).1.2.1, fun A h => ?_⟩
      have := ((aux_sym_4723 g r _ c0).2.2.2 _ (aux_sym_2974 𝔲 X) fun Y => by
        rw [c1 𝔲 X q, i, ← mul_assoc, ← mul_assoc, (aux_eq_lem_9145 p).2, one_mul, mul_assoc, (aux_eq_lem_9145 p).2, mul_one]).2.1 A h
        (((aux_sym_8362 g r).2.2 _ a).2.2.2.2.2 𝔲 hu).1.2.1
      rwa [i] at this
    obtain ⟨b, c, hc, w⟩ := (aux_sym_6905 g r T m.src).1
    have pα := aux_lem_5814 aux_sym_1112 b hc
    obtain ⟨a1, a2, a3, -⟩ := mv pα m.src
    obtain ⟨M, hM, G⟩ := g1 g
    obtain ⟨τ', u₀, m₀, -⟩ := G M hM dvd_rfl σ _ a1.2
    obtain ⟨T₁, u₁, m₁, -⟩ := ga g r σ _ τ' u₀ a1 m₀ 1 one_pos
    obtain ⟨β, pβ, aux_sym_3262, rfl⟩ := g2 g r σ _ _ _ _ _ _ pα m m₁
    obtain ⟨B, L₀, s, e⟩ := aux_sym_16 aux_sym_3490 m1 aux_sym_8362 aux_sym_6905 a1 hu w
    obtain ⟨γ, B', h_step_5350, t1, s', t2, aux_sym_9222⟩ := aux_sym_8482 l1 aux_sym_1247 aux_sym_3490 aux_sym_5655 aux_sym_421 aux_sym_4629 m1 aux_sym_1112 aux_sym_9946 hF aux_sym_8407 m₁ s
    obtain ⟨-, c2, -, aux_sym_10046⟩ := mv pβ m.tgt
    obtain ⟨d1, d2, -, aux_sym_5663⟩ := mv h_step_5350 m₁.tgt
    obtain ⟨f1, f2⟩ := aux_lem_19054 aux_sym_3490 m1 aux_sym_8362 aux_sym_6905 d1 s'
    have aux_sym_2616 := (aux_lem_19054 aux_sym_3490 m1 aux_sym_8362 aux_sym_6905 a1 s).2
    have aux_sym_9157 := (congrArg sd t1).trans (aux_sym_4629 g σ _ _ _ m₁.pure).1
    have aux_sym_3991 : aux_sym_5355 (aux_sym_2974 𝔲 _) (complexDef_601 γ (complexDef_601 β T')) ≤ aux_sym_5355 _ _ := Submodule.finrank_mono (Submodule.span_mono (Set.image_mono f1))
    rw [← e] at aux_sym_2616 aux_sym_9222
    refine ⟨by omega, fun h => ?_⟩
    rw [← t1, ← aux_sym_21 aux_sym_1247 aux_sym_3490 aux_sym_6849 m1 aux_sym_1112 aux_sym_9946 aux_sym_8362 aux_sym_4723 aux_sym_6905 d1 hu s' (by omega)] at aux_sym_9222
    exact aux_lem_8939 (aux_eq_lem_9145 pα).1 (aux_eq_lem_9145 pβ).1 (aux_lem_10222 aux_sym_3262) (aux_lem_8939 (α := 1) (α' := 1) (one_mul 1) (aux_eq_lem_9145 h_step_5350).1
      (fun N _ => ⟨1, one_pos, fun K _ _ => ⟨0, by simp [aux_eq_lem_8533, aux_sym_7331]⟩⟩) aux_sym_9222 (fun A h => by simpa using h) aux_sym_5663) a3 aux_sym_10046
  intro σ T T' u 𝔲 m hu
  obtain ⟨w, m', hw⟩ := ((aux_sym_8244 g r).1 σ T T' u m).1
  have a := (main _ _ _ _ 𝔲 m' hu).1
  exact ⟨le_antisymm (main _ _ _ _ 𝔲 m hu).1 a, aux_lem_5489 m.aux_sym_6375 hw ((main _ _ _ _ 𝔲 m hu).2 a)⟩

end aux_sym_2832.G
