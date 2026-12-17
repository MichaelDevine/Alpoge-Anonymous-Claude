import Proofs.Matrix.MatrixSubmoduleLinearMapEq69

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.aux_sym_7646
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S Kronecker
open aux_sym_9078 (aux_sym_6975 aux_sym_2941 AuxNs196 aux_sym_822 aux_sym_345 aux_sym_5458 AuxNs1460)
open aux_sym_2832 (aux_sym_241 aux_sym_6869 aux_sym_7739 aux_sym_175 aux_sym_7858 aux_sym_8656 AuxNs4330 aux_sym_358 aux_sym_267 AuxNs3229 aux_decl_405)
variable {n g r : ℕ} {D : aux_sym_2482 n} {μ₀ μ μ' : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲)

theorem aux_lem_30204 {β δ} (h : ∀ x, ∃ y, e.ρ y * β = β * e.ρ x ∧ e.α *ᵥ y = δ *ᵥ e.α *ᵥ x) : ∃ γ, AuxNs297 e β δ γ := by
  choose y p q using h
  have c : ∀ k, (of fun i k => y (Pi.single k 1) i) *ᵥ Pi.single k 1 = y (Pi.single k 1) := fun k => mulVec_single_one _ k
  refine ⟨of fun i k => y (Pi.single k 1) i, toLin'.injective ((Pi.basisFun ℚ _).ext fun k => ?_), fun x =>
    LinearMap.congr_fun (f := LinearMap.mulRight ℚ β ∘ₗ e.ρ ∘ₗ mulVecLin _) (g := LinearMap.mulLeft ℚ β ∘ₗ e.ρ)
      ((Pi.basisFun ℚ _).ext fun k => ?_) x⟩
  · simp only [Pi.basisFun_apply, toLin'_apply, ← mulVec_mulVec, c, q]
  · simp only [Pi.basisFun_apply, LinearMap.comp_apply, mulVecLin_apply, c]; exact p _
theorem aux_sym_7285 : AuxNs1460 fun M => ∀ β β' δ γ, AuxNs297 e β δ γ → β * β' = 1 → AuxStruct101 M (β - 1) → AuxStruct101 2⁻¹ β' → AuxStruct101 M (δ - 1) → AuxStruct101 1 γ := by
  obtain ⟨l, hl⟩ := (e.ρ.prod e.α.mulVecLin).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun x y h => inj e (congrArg Prod.fst h) (congrArg Prod.snd h))
  obtain ⟨N, hN, h1⟩ := aux_lt_lem_1085 (of_matrix_lem_22 (f := fun X => of fun i (_ : Unit) => (l ∘ₗ .inl ℚ _ _) X i)
    ⟨fun _ _ => by rw [map_add]; rfl, fun _ _ => by rw [map_smul]; rfl⟩ one_pos)
  refine aux_sym_6693 (aux_lem_9112 (of_matrix_lem_22 (f := fun X : aux_sym_5046 B.D.n ℚ => LinearMap.toMatrix' (l ∘ₗ .inr ℚ _ _) * X * e.α)
    ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ one_pos) (aux_lem_5978 fun k => of_matrix_lem_22
      (f := fun X => X * e.ρ (Pi.single k 1) - e.ρ (Pi.single k 1) * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ (Nat.mul_pos hN two_pos)))
    ?_
  rintro M - ⟨h2, h3⟩ β β' δ γ h i p p' q
  suffices AuxStruct101 (1 : ℕ) (γ - 1) by simpa using this.aux_sym_62.add aux_lem_851
  intro j k
  have := LinearMap.congr_fun hl ((γ - 1) *ᵥ Pi.single k 1)
  change l (e.ρ _, e.α.mulVecLin _) = _ at this
  rw [← Prod.fst_add_snd (_, _), map_add] at this
  convert add_mem (h1 _ (((h3 k _ p).mul p').mono 1 (by simp)) j ()) (h2 _ q j k) using 1
  have c1 : ∀ v, e.ρ ((γ - 1) *ᵥ v) = ((β - 1) * e.ρ v - e.ρ v * (β - 1)) * β' := fun v => by
    rw [show (β - 1) * e.ρ v - e.ρ v * (β - 1) = (e.ρ (γ *ᵥ v) - e.ρ v) * β by rw [sub_mul (e.ρ _), h.2]; noncomm_ring, mul_assoc, i, mul_one,
      sub_mulVec, one_mulVec, map_sub]
  have c2 : ∀ v, (LinearMap.toMatrix' (l ∘ₗ .inr ℚ _ _) * (δ - 1) * e.α) *ᵥ v = l (0, e.α *ᵥ (γ - 1) *ᵥ v) := fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← toLin'_apply (LinearMap.toMatrix' _), toLin'_toMatrix', sub_mulVec, sub_mulVec, mulVec_sub, h.aux_decl_274,
      one_mulVec, one_mulVec]; rfl
  exact .trans (by simp) ((congrFun this j).symm.trans (congrArg₂ (· + ·) (congrArg (fun X => l (X, 0) j) (c1 _))
    ((congrFun (c2 _) j).symm.trans (congrFun (mulVec_single_one _ k) j))))
def AuxNs76 : Matrix (aux_sym_6975 g × aux_sym_6975 g) (Fin n) ℚ :=
  LinearMap.toMatrix' (⟨⟨vec, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ LinearMap.mulRight ℚ (J (Fin g) ℚ) ∘ₗ aux_decl_77 e)
theorem aux_eq_lem_10049 (x : aux_sym_3583 n ℚ) : AuxNs76 e *ᵥ x = vec (aux_decl_77 e x * J (Fin g) ℚ) := by rw [← toLin'_apply, AuxNs76, toLin'_toMatrix']; rfl
theorem eq_of_matrix_lem_503 {a b : Type} (X : Matrix a a ℚ) (Y : Matrix b b ℚ) :
    aux_sym_3042 ℝ (fromBlocks (X ⊗ₖ X) 0 0 Y) = fromBlocks (aux_sym_3042 ℝ X ⊗ₖ aux_sym_3042 ℝ X) 0 0 (aux_sym_3042 ℝ Y) := by
  ext (i | i) (j | j) <;> simp [aux_sym_3042]
theorem of_matrix_lem_196 {a b : Type} [DecidableEq a] [DecidableEq b] {q} {X : Matrix a a ℚ} {Y : Matrix b b ℚ} (p : AuxStruct101 q (X - 1)) (p' : AuxStruct101 1 X)
    (h : AuxStruct101 q (Y - 1)) : AuxStruct101 q (fromBlocks (X ⊗ₖ X) 0 0 Y - 1) := by
  rw [← fromBlocks_one, ← one_kronecker_one]
  rintro (i | i) (j | j)
  · convert add_mem (aux_lem_16816 (q' := q) 1 (by simp) (aux_lem_29046 (p i.1 j.1) (p' i.2 j.2)))
      (aux_lem_16816 1 (by simp) (aux_lem_29046 (aux_lem_851 i.1 j.1) (p i.2 j.2))) using 1
    change X i.1 j.1 * X i.2 j.2 - (1 : Matrix a a ℚ) i.1 j.1 * (1 : Matrix a a ℚ) i.2 j.2 = _
    simp only [Matrix.sub_apply]; ring
  exacts [sub_mem (zero_mem _) (zero_mem _), sub_mem (zero_mem _) (zero_mem _), h i j]
variable (a : AuxStruct182) (h₀ : μ₀ ∈ aux_sym_8060 D)
include a
section
variable {e} {F : Fin r → Matrix (Fin n) (aux_sym_6975 g) ℚ} (hF : AuxNs5709 e F)
include hF
theorem AuxNs5709.aux_sym_5505 {A : AuxNs196 g ℚ} : (∃ u : aux_sym_5046 n ℚ, ∀ j, A * aux_decl_224 e j = aux_decl_224 e j * u) ↔ ∀ i j, A * (aux_decl_224 e i * F j) = aux_decl_224 e i * F j * A := by
  refine ⟨fun ⟨u, h⟩ i j => ?_, fun h => ?_⟩
  · rw [← mul_one (_ * A), ← hF.1, Finset.mul_sum, ← Matrix.mul_assoc, h, Finset.sum_eq_single j (fun k _ o => ?_) (by simp)]
    all_goals rw [mul_assoc, ← Matrix.mul_assoc A, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (aux_decl_224 e i) (F j), hF.2.2]
    exacts [by rw [if_pos rfl, aux_eq_lem_10443 e a], by simp [o.symm]]
  · rcases isEmpty_or_nonempty (Fin r) with o | ⟨⟨k⟩⟩
    · exact ⟨0, o.elim⟩
    · refine ⟨F k * A * aux_decl_224 e k, fun j => ?_⟩
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc, Matrix.mul_assoc, hF.2.2, if_pos rfl, aux_eq_lem_10443 e a]
include h₀
theorem AuxNs5709.aux_eq_lem_9485 (m : μ ∈ aux_sym_94 D μ₀) (i j) : aux_sym_3042 ℝ (aux_decl_224 e i * F j) * aux_sym_822 (aux_sym_358 (e.σ μ).1) = aux_sym_822 (aux_sym_358 (e.σ μ).1) * aux_sym_3042 ℝ (aux_decl_224 e i * F j) :=
  of_linear_map_lem_17 fun φ => by
    rw [aux_eq_lem_4021, aux_sym_6485, eq_of_linear_map_lem_11 e a m]
    refine ((hF.aux_sym_5505 a).1 ⟨(ad D.L ℚ (φ ∘ aux_sym_10170 μ) - aux_sym_8248 D ℚ (φ ∘ aux_sym_10170 μ) • 1) * aux_sym_918 D ℚ, fun j => aux_eq_lem_4159 fun v => ?_⟩ i j).symm
    conv_lhs => rw [← aux_eq_lem_10443 e a]
    simp only [← mulVec_mulVec, (aux_sym_9434 e).1 (aux_sym_7835 e a h₀ _ (aux_lem_15571 (aux_sym_341 v)).1), sub_mulVec, smul_mulVec, one_mulVec]
end
theorem aux_lem_11738 (m : μ ∈ aux_sym_94 D μ₀) : (aux_sym_3042 ℝ (-J (Fin g) ℚ) * aux_sym_822 (aux_sym_358 (e.σ μ).1)).PosDef := by
  rw [show aux_sym_3042 ℝ (-J (Fin g) ℚ) = -aux_sym_3042 ℝ (J (Fin g) ℚ) from Matrix.ext fun _ _ => Rat.cast_neg _, aux_eq_lem_15628, neg_mul]
  exact ((a.G.f.fld_267 g).1 _ (aux_sym_653 e m).1.1.2).2.2.1
include h₀
theorem aux_eq_lem_12611 (m : μ ∈ aux_sym_94 D μ₀) {θ} (h : θ = fromBlocks (aux_sym_822 (aux_sym_358 (e.σ μ).1) ⊗ₖ aux_sym_822 (aux_sym_358 (e.σ μ).1)) 0 0 (aux_sym_2332 B.D.L (e.σ μ).2)) :
    (aux_sym_3042 ℝ (fromBlocks ((-J (Fin g) ℚ) ⊗ₖ (-J (Fin g) ℚ)) 0 0 (-aux_sym_9261 B.D.L ℚ)) * θ).PosDef ∧
      θ * aux_sym_3042 ℝ (fromRows (AuxNs76 e) e.α) = aux_sym_3042 ℝ (fromRows (AuxNs76 e) e.α) * (1 + (2 : ℝ)⁻¹ • ad D.L ℝ (aux_sym_10170 μ) ^ 2) := by
  subst h
  have sq : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ} {A : Matrix ι (Fin n) ℝ}, N * A = A * ad D.L ℝ (aux_sym_10170 μ) →
      (1 + (2 : ℝ)⁻¹ • N ^ 2) * A = A * (1 + (2 : ℝ)⁻¹ • ad D.L ℝ (aux_sym_10170 μ) ^ 2) := fun h => by
    simp only [pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, h, Matrix.one_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
  constructor
  · simp only [eq_of_matrix_lem_503, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul]
    refine of_matrix_lem_194 ((aux_lem_11738 e a m).kronecker (aux_lem_11738 e a m)) ?_
    rw [show aux_sym_3042 ℝ (-aux_sym_9261 B.D.L ℚ) = -aux_sym_3042 ℝ (aux_sym_9261 B.D.L ℚ) from Matrix.ext fun _ _ => Rat.cast_neg _, S.aux_eq_lem_13213, neg_mul]
    exact (connectedComponentIn_subset _ _ (aux_sym_653 e m).1.2).2
  · rw [show aux_sym_3042 ℝ (fromRows (AuxNs76 e) e.α) = fromRows (aux_sym_3042 ℝ (AuxNs76 e)) (aux_sym_3042 ℝ e.α) by ext (i | i) j <;> rfl, fromBlocks_mul_fromRows, fromRows_mul]
    simp only [Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · rw [← sq (N := 1 ⊗ₖ aux_sym_822 (aux_sym_358 (e.σ μ).1) + aux_sym_822 (aux_sym_358 (e.σ μ).1) ⊗ₖ 1) (of_linear_map_lem_17 fun φ => ?_)]
      · congr 1
        simp only [pow_two, add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one, ((a.G.f.fld_267 g).1 _ (aux_sym_653 e m).1.1.2).1, aux_sym_358]
        rw [← neg_one_smul ℝ (1 : AuxNs196 g ℝ), kronecker_smul, smul_kronecker, one_kronecker_one]
        module
      · rw [aux_eq_lem_4021, aux_sym_6485, S.aux_eq_lem_3564, show Matrix.map _ φ = 1 ⊗ₖ (aux_sym_822 (aux_sym_358 (e.σ μ).1)).map φ + (aux_sym_822 (aux_sym_358 (e.σ μ).1)).map φ ⊗ₖ 1 by
          ext; simp [one_apply, apply_ite φ], eq_of_linear_map_lem_11 e a m]
        refine aux_eq_lem_4159 fun v => ?_
        simp only [← mulVec_mulVec, aux_eq_lem_10049, add_mulVec, kronecker_mulVec_vec, (aux_eq_lem_5168 e a h₀ _ _).1, mul_assoc, aux_lem_30949 (aux_sym_5602 e a _).2.1, ← vec_add]
        congr 1
        simp [sub_mul, sub_eq_add_neg, add_mul, mul_assoc]
    · rw [← sq (N := ad B.D.L ℝ (aux_sym_3042 ℝ e.α *ᵥ aux_sym_10170 μ)) (of_linear_map_lem_17 fun φ => by rw [aux_eq_lem_4021, aux_sym_6485, S.aux_eq_lem_3564, S.aux_eq_lem_3564, aux_eq_lem_13155, (e.aux_sym_1028 _).2.1]),
        aux_sym_7256 e m, aux_sym_8511, smul_pow, smul_smul, aux_sym_2332]
      norm_num
theorem aux_sym_302 : AuxNs1460 fun M => ∀ μ ∈ aux_sym_94 D μ₀, ∀ μ' ∈ aux_sym_94 D μ₀, ∀ (γ : aux_sym_5458 g) δ, aux_sym_6671.auxDef_4889 B.D.L B.D.y₀ δ → aux_sym_9078.AuxNs1940 M γ.1 1 → aux_sym_2711 M δ.1 1 →
    aux_sym_3042 ℝ (aux_sym_345 γ.1) * aux_sym_822 (aux_sym_358 (e.σ μ).1) = aux_sym_822 (aux_sym_358 (e.σ μ').1) * aux_sym_3042 ℝ (aux_sym_345 γ.1) → (e.σ μ').2 = aux_sym_47 δ (e.σ μ).2 → ∀ x,
      (∃ y, aux_decl_77 e y = aux_sym_345 γ.1 * aux_decl_77 e x * (aux_sym_345 γ.1)⁻¹ ∧ e.α *ᵥ y = aux_sym_5088 δ *ᵥ e.α *ᵥ x) ∧ aux_sym_345 γ.1 * aux_sym_2167 e x ∈ LinearMap.range (aux_sym_2167 e) := by
  obtain ⟨F, hF⟩ := aux_decl_695 e a
  refine aux_sym_6693 (aux_lem_9112 (matrix_eq_lem_173 (fromBlocks ((-J (Fin g) ℚ) ⊗ₖ (-J (Fin g) ℚ)) 0 0 (-aux_sym_9261 B.D.L ℚ)) ?_ (fromRows (AuxNs76 e) e.α))
    (aux_lem_5978 fun i => aux_lem_5978 fun j => aux_sym_5093 (-J (Fin g) ℚ) (aux_decl_224 e i * F j))) ?_
  · rw [fromBlocks_transpose, ← kroneckerMap_transpose, transpose_neg, transpose_neg, aux_eq_lem_13520, J_transpose]
    ext (i | i) (j | j) <;> simp
  rintro M - ⟨h, h'⟩ μ m μ' m' γ δ d p q c y x
  have s := ((a.G.f.fld_1768 g).2.1 γ).1
  have s' : (aux_sym_345 γ.1)ᵀ * -J (Fin g) ℚ * aux_sym_345 γ.1 = -J (Fin g) ℚ := by rw [mul_neg, neg_mul, SymplecticGroup.mem_iff'.1 s]
  have p : AuxStruct101 M (aux_sym_345 γ.1 - 1) := of_matrix_lem_380 p
  constructor
  · obtain ⟨u, hu⟩ := h (fromBlocks (aux_sym_345 γ.1 ⊗ₖ aux_sym_345 γ.1) 0 0 (aux_sym_5088 δ)) (fromBlocks (aux_sym_345 γ⁻¹.1 ⊗ₖ aux_sym_345 γ⁻¹.1) 0 0 (aux_sym_5088 δ⁻¹)) _ _ _ _
      (by simp [fromBlocks_multiply, ← mul_kronecker_mul, (aux_eq_lem_13438 γ).1, (aux_lem_692 δ).1, -SymplecticGroup.coe_inv]) (of_matrix_lem_196 p (aux_lem_29562 _) (of_matrix_lem_380 q))
      (.aux_sym_7739 (((aux_lem_29562 _).aux_sym_6806 (aux_lem_29562 _)).mono 1 (by simp)) matrix_lem_98 matrix_lem_98 (aux_lem_29562 _))
      (by simp only [fromBlocks_transpose, ← kroneckerMap_transpose, fromBlocks_multiply, ← mul_kronecker_mul, s', transpose_zero,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]; rw [mul_neg, neg_mul, (aux_sym_10627 d).aux_sym_9261 (aux_lem_692 δ).1])
      (aux_eq_lem_12611 e a h₀ m rfl).1 (aux_eq_lem_12611 e a h₀ m' rfl).1 (aux_eq_lem_12611 e a h₀ m rfl).2 (aux_eq_lem_12611 e a h₀ m' rfl).2 (by
        simp only [eq_of_matrix_lem_503, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, c]
        rw [y, aux_sym_47, ← aux_eq_lem_12438, (aux_sym_1714.1 (aux_sym_10627 d)).aux_sym_2332 (g' := aux_sym_3042 ℝ (aux_sym_5088 δ⁻¹)) (by rw [← eq_of_matrix_lem_643, (aux_lem_692 δ).1, aux_eq_lem_9661]), mul_assoc, ← eq_of_matrix_lem_643,
          (aux_lem_692 δ).2, aux_eq_lem_9661, mul_one])
    rw [fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at hu
    simp only [Matrix.zero_mul, add_zero, zero_add] at hu
    refine ⟨u *ᵥ x, ?_, by rw [mulVec_mulVec, ← hu.2, mulVec_mulVec]⟩
    have := congrArg (· *ᵥ x) hu.1
    simp only [← mulVec_mulVec, aux_eq_lem_10049, kronecker_mulVec_vec, vec_inj] at this
    rw [SymplecticGroup.inv_eq_symplectic_inv _ s]
    linear_combination (norm := noncomm_ring) this * J (Fin g) ℚ + aux_decl_77 e (u *ᵥ x) * J_squared (Fin g) ℚ
  · obtain ⟨u, hu⟩ := (hF.aux_sym_5505 a).2 fun i j => h' i j _ _ _ _ (aux_eq_lem_13438 γ).1 p (aux_lem_29562 _) s' (aux_lem_11738 e a m') (hF.aux_eq_lem_9485 a h₀ m i j) (hF.aux_eq_lem_9485 a h₀ m' i j) c
    exact ⟨u *ᵥ x, ((aux_sym_9434 e).2 fun j => by rw [mulVec_mulVec, hu, mulVec_mulVec]).symm⟩
theorem aux_lem_17562 {s} (h : s ∈ G D ℚ 2) : AuxNs297 e (aux_sym_175 1 0 (aux_sym_6886 e s)) 1 (1 + ad D.L ℚ s) := by
  refine ⟨by rw [Matrix.mul_add, (e.aux_sym_1028 s).2.1, aux_eq_zero_lem_1253 e h, aux_eq_zero_lem_1359]; simp, fun x => ?_⟩
  rw [add_mulVec, one_mulVec, aux_eq_lem_10312, aux_eq_lem_7754 (aux_sym_1853 h₀) x h, ← neg_smul, map_add, map_smul, aux_sym_198 e a h₀ x, aux_decl_48 e a h,
    ((a.l.aux_sym_1008 g r).1 ℚ _ _ _ _ _ _ _ _ _).1, aux_sym_4629 a (one_mem _) _ _ _ _ _ (aux_sym_5602 e a x).2.1]
  simp [aux_sym_6869]
theorem aux_decl_209 : AuxNs1460 fun M => ∀ μ ∈ aux_sym_94 D μ₀, ∀ μ' ∈ aux_sym_94 D μ₀, ∀ (β : aux_sym_5458 (g + r)) δ, AuxNs3229 β → aux_sym_6671.auxDef_4889 B.D.L B.D.y₀ δ →
    aux_sym_9078.AuxNs1940 M (aux_sym_2832.aux_sym_8626 β.1) 1 → (∀ i j, (M : ℤ) ∣ β.1 (aux_sym_7858 g r (.inl i)) (.inr (Fin.natAdd g j))) → aux_sym_2711 M δ.1 1 →
      e.σ μ' = (aux_sym_9078.aux_sym_47 β.1 (e.σ μ).1, aux_sym_47 δ (e.σ μ).2) → ∃ γ, AuxStruct101 1 γ ∧ AuxNs297 e (aux_sym_345 β.1) (aux_sym_5088 δ) γ := by
  refine aux_sym_6693 (aux_lem_9112 (aux_lem_9112 (aux_sym_302 e a h₀) (aux_sym_7285 e)) (Q := (2 ∣ ·)) ⟨2, two_pos, fun _ _ h => h⟩)
    ?_
  rintro M - ⟨⟨h, h'⟩, k, hk⟩ μ m μ' m' β δ p d c1 c2 aux_sym_10146 w
  obtain ⟨-, γ, b, c, e1, e2⟩ := (a.l.fld_164 g r).2.2.1 β p
  have s := ((a.G.f.fld_1768 g).2.1 γ).1
  have hb : AuxStruct101 M (b.map (Int.cast : ℤ → ℚ)) := by
    rw [← (congrArg (aux_decl_724 _ _) e2).trans (aux_eq_lem_13456 ..)]
    exact of_matrix_lem_385 (Z := β.1.submatrix _ _) c2
  have hc := aux_lem_29562 c
  generalize b.map (Int.cast : ℤ → ℚ) = b, c.map (Int.cast : ℤ → ℚ) = c at e2 hb hc
  have key := fun (φ : ℂ →ₗ[ℚ] ℚ) t A v S (u : e.ρ (φ ∘ ((2 * I) • μ)) = aux_sym_241 t A v S) (i : aux_sym_2941 A) => aux_decl_453 e a (x := φ ∘ ((2 * I) • μ'))
    ((IsUnit.of_mul_eq_one _ (e2 ▸ (aux_eq_lem_13438 β).1)).mul_right_cancel (.trans (by
      have := congrArg (Matrix.map · φ) (complex_eq_lem_311 a p (aux_sym_653 e m).1.1).2
      simp only [aux_eq_lem_4021, aux_sym_6485, show aux_sym_9078.aux_sym_47 β.1 (e.σ μ).1 = _ from (congrArg Prod.fst w).symm, (aux_sym_653 e m).2.2, (aux_sym_653 e m').2.2, eq_of_matrix_linear_map_lem_5] at this
      rwa [← e2, ← u]) (aux_sym_4629 a s b ((2 : ℚ)⁻¹ • c) t v S i)))
  replace h := h μ m μ' m' γ δ d (e1 ▸ c1) aux_sym_10146 (of_linear_map_lem_17 fun φ => by
    rw [aux_eq_lem_4021, aux_sym_6485, eq_of_linear_map_lem_11 e a m, eq_of_linear_map_lem_11 e a m', show aux_decl_77 e (φ ∘ aux_sym_10170 μ') = _ from (key (φ ∘ₗ reLm.restrictScalars ℚ) _ _ _ _ (aux_sym_198 e a h₀ _)
      (aux_sym_5602 e a _).2.1).1, inv_eq_right_inv (aux_eq_lem_13438 γ).1, mul_assoc, (aux_eq_lem_13438 γ).2, mul_one]; rfl) (congrArg Prod.snd w)
  have r1 : ∀ x, ∀ v ∈ LinearMap.range (aux_sym_2167 e), aux_decl_77 e x * v ∈ LinearMap.range (aux_sym_2167 e) := by
    rintro x _ ⟨y, rfl⟩
    exact ⟨_, by rw [← aux_sym_7835 e a h₀ x (aux_lem_15571 (aux_sym_341 y)).1, (aux_sym_5409 e a y).2.1]⟩
  have r2 : ∀ v ∈ LinearMap.range (aux_sym_2167 e), ∀ v' ∈ LinearMap.range (aux_sym_2167 e), aux_sym_6869 v v' ∈ LinearMap.range (aux_sym_6886 e) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨_, by rw [← aux_sym_4233 e a h₀ (aux_lem_15571 (aux_sym_341 x)).1 (aux_lem_15571 (aux_sym_341 y)).1, (aux_sym_5409 e a y).2.1, (aux_sym_5409 e a x).2.1]⟩
  obtain ⟨φ, q⟩ := aux_lem_9409 e a
  obtain ⟨-, aux_sym_5336, aux_sym_5555⟩ := key φ _ _ _ _ (q μ m _ rfl).1 (by simp [aux_sym_2941])
  simp only [mul_zero, zero_mul, Matrix.zero_mul, sub_zero, one_smul, (aux_lem_25542 _).2.1, smul_zero, mul_one, smul_smul] at aux_sym_5336 aux_sym_5555
  have aux_sym_9404 : b ∈ LinearMap.range (aux_sym_2167 e) := by
    rw [← sub_eq_iff_eq_add'.2 aux_sym_5336]; exact sub_mem ⟨_, rfl⟩ (h _).2
  obtain ⟨z, hz⟩ : (2 : ℚ)⁻¹ • c ∈ LinearMap.range (aux_sym_6886 e) := Submodule.smul_mem _ _ (by
    rw [mul_inv_cancel₀ two_ne_zero, one_smul] at aux_sym_5555
    rw [← sub_eq_iff_eq_add'.2 aux_sym_5555]; exact sub_mem ⟨_, rfl⟩ (add_mem ⟨_, rfl⟩ (r2 _ aux_sym_9404 _ (h _).2)))
  rw [← (aux_sym_5409 e a z).2.2] at hz
  have aux_sym_1112 := aux_sym_1112 (D := D) z
  generalize aux_sym_3199 D ℚ *ᵥ z = z at hz aux_sym_1112
  obtain ⟨u, hu⟩ := aux_lem_30204 e (β := aux_sym_175 (aux_sym_345 γ.1) b 0) (δ := aux_sym_5088 δ) fun x => by
    obtain ⟨⟨y, aux_sym_2778, y2⟩, h_step_28263⟩ := h x
    obtain ⟨v, aux_sym_6589⟩ := add_mem (sub_mem h_step_28263 (r1 y _ aux_sym_9404)) (Submodule.smul_mem _ (-aux_sym_8248 D ℚ x) aux_sym_9404)
    obtain ⟨t, ht⟩ := sub_mem (add_mem (LinearMap.mem_range_self _ x) (r2 _ aux_sym_9404 _ h_step_28263)) (Submodule.smul_mem _ (2 : ℚ)⁻¹ (r2 _ aux_sym_9404 _ (r1 y _ aux_sym_9404)))
    obtain ⟨u, u1, aux_sym_8753⟩ := mk e a (-aux_sym_8248 D ℚ x) y v t
    exact ⟨u, by rw [aux_sym_198 e a h₀ x, aux_sym_4629 a s _ _ _ _ _ (aux_sym_5602 e a x).2.1, u1, aux_sym_6589, ht, aux_sym_2778, smul_zero, add_zero], aux_sym_8753.trans y2⟩
  have aux_sym_7858 : aux_sym_175 1 0 (aux_sym_6886 e z) * aux_sym_175 (aux_sym_345 γ.1) b 0 = aux_sym_345 β.1 := by
    rw [(((a.l.fld_164 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, e2, hz]; simp [aux_sym_6869]
  have aux_sym_7635 : AuxStruct101 2⁻¹ (aux_sym_175 1 (0 : aux_sym_8656 g r ℚ) (aux_sym_6886 e z) - 1) :=
    aux_lem_22816 (by simpa using matrix_lem_98) matrix_lem_98 (by simpa using matrix_lem_98) (by simpa [hz] using hc.aux_sym_10448 2⁻¹)
  have aux_sym_7502 : AuxStruct101 1 (ad D.L ℚ z) := by
    have := e.aux_sym_5846 z aux_sym_1112 fun i j => by
      obtain ⟨k, hk⟩ := aux_sym_7635 i j
      rw [aux_decl_48 e a aux_sym_1112, show aux_sym_241 0 0 0 (aux_sym_6886 e z) i j = (aux_sym_175 1 (0 : aux_sym_8656 g r ℚ) (aux_sym_6886 e z) - 1) i j by
        obtain ⟨i, rfl⟩ := (aux_sym_2832.aux_sym_7858 g r).surjective i
        obtain ⟨j, rfl⟩ := (aux_sym_2832.aux_sym_7858 g r).surjective j
        rcases i with i | i | i <;> rcases j with j | j | j <;> simp [aux_sym_175, aux_sym_241, aux_sym_7739, one_apply], ← hk]
      simp [mul_left_comm]
    intro i j
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sum_mem fun k _ => ⟨(z k).num * D.L.c k i j, by simp [Rat.coe_int_num_of_den_eq_one (this k)]⟩
  refine ⟨_, (aux_lem_851.add aux_sym_7502).aux_sym_1372 (h' _ (aux_sym_345 β⁻¹.1 * aux_sym_175 1 0 (aux_sym_6886 e z)) _ _ hu (mul_eq_one_comm.1 (by rw [mul_assoc, aux_sym_7858, (aux_eq_lem_13438 β).2]))
    (aux_lem_22816 (of_matrix_lem_380 (e1 ▸ c1)) hb ((hb.aux_sym_79.aux_sym_1372 aux_lem_13385).aux_sym_1372 (aux_lem_29562 _)) (matrix_lem_98.aux_sym_60 ((((hb.aux_sym_79.aux_sym_1372 aux_lem_13385).mul hb).aux_sym_10448 _).mono k ?_)))
    ((aux_lem_29562 _).aux_sym_2765 ?_) (of_matrix_lem_380 aux_sym_10146)), by simpa [aux_sym_7858] using (aux_lem_17562 e a h₀ aux_sym_1112).mul hu⟩
  · rw [hk]; push_cast; ring
  · simpa using aux_sym_7635.add (aux_lem_851.mono 2 (by simp))
end AuxNs1671.aux_sym_7646
