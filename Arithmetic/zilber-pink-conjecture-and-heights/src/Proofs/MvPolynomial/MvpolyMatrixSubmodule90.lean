import Proofs.MvPolynomial.MvpolyMatrixComplexEqZero2
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleMem6
import Proofs.MvPolynomial.MvpolyMatrixSubgroup21
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_6091
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14)
open MvPolynomial (eval)
open aux_sym_9078.aux_sym_10572
open aux_sym_9078.aux_sym_5475 (AuxStruct325)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def aux_sym_151 {R : Type} [Zero R] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) R) : Matrix (Fin (m + m)) (Fin (n + n)) R :=
  (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
section
variable {R R' : Type} [CommRing R] [CommRing R'] {m n k : ℕ}
theorem eq_of_matrix_lem_880 (A B : Matrix (Fin m) (Fin n) R) (C D : Matrix (Fin n) (Fin k) R) : aux_sym_151 A B * aux_sym_151 C D = aux_sym_151 (A * C) (B * D) := by
  simp [aux_sym_151, fromBlocks_multiply]
theorem matrix_eq_lem_311 : aux_sym_151 (1 : Matrix (Fin m) (Fin m) R) 1 = 1 := by simp [aux_sym_151]
theorem aux_lem_25868 (A B : Matrix (Fin m) (Fin n) R) (f : R → R') (h : f 0 = 0) : (aux_sym_151 A B).map f = aux_sym_151 (A.map f) (B.map f) := by
  rw [aux_sym_151, aux_sym_151, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ h]
theorem eq_of_matrix_lem_391 (A B : Matrix (Fin m) (Fin n) R) : (aux_sym_151 A B)ᵀ = aux_sym_151 Aᵀ Bᵀ := by simp [aux_sym_151, fromBlocks_transpose]
theorem eq_of_matrix_lem_794 (A B C D : Matrix (Fin m) (Fin n) R) : aux_sym_151 A B + aux_sym_151 C D = aux_sym_151 (A + C) (B + D) := by
  ext a b
  simp only [aux_sym_151, Matrix.add_apply, submatrix_apply]
  rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b <;> simp
theorem eq_of_matrix_lem_111 (c : R) (A B : Matrix (Fin m) (Fin n) R) : c • aux_sym_151 A B = aux_sym_151 (c • A) (c • B) := by
  ext a b
  simp only [aux_sym_151, Matrix.smul_apply, submatrix_apply]
  rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b <;> simp
theorem eq_of_matrix_lem_170 (A B : Matrix (Fin m) (Fin n) R) : -aux_sym_151 A B = aux_sym_151 (-A) (-B) := by
  simpa using eq_of_matrix_lem_111 (-1) A B
theorem eq_of_matrix_lem_878 {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) (hB : B.PosDef) : (aux_sym_151 A B)⁻¹ = aux_sym_151 A⁻¹ B⁻¹ :=
  inv_eq_right_inv (by rw [eq_of_matrix_lem_880, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hA.isUnit),
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hB.isUnit), matrix_eq_lem_311])
end
theorem aux_sym_1124 (j : Bool) (i : Fin g) : aux_sym_9982 j (Fin.castAdd r i) = Fin.castAdd (r + r) (aux_sym_240 j i) := by
  cases j <;> simp [aux_sym_9982, aux_sym_6586, aux_sym_240]
theorem aux_eq_lem_2584 (j : Bool) (i : Fin r) : aux_sym_9982 j (Fin.natAdd g i) = Fin.natAdd (g + g) (aux_sym_240 j i) := by
  cases j <;> simp [aux_sym_9982, aux_sym_6586, aux_sym_240]
theorem aux_injective_lem_331 (j : Bool) : Function.Injective (aux_sym_9982 (g := g) (r := r) j) := fun a b h => by
  cases j <;> simpa [aux_sym_9982] using h
theorem aux_eq_lem_5317 (A B : aux_sym_3628 (g + r)) (i j : Bool) (a b : Fin (g + r)) :
    aux_sym_2836 A B (aux_sym_9982 i a) (aux_sym_9982 j b) = if i = j then cond j B A a b else 0 := by
  cases i <;> cases j <;> simp [aux_sym_2836, aux_sym_9982]
theorem eq_of_matrix_lem_852 {R : Type} [Zero R] {m n : ℕ} {M : Matrix (Fin (m + m)) (Fin (n + n)) R} {A B : Matrix (Fin m) (Fin n) R}
    (h : ∀ i j a b, M (aux_sym_240 i a) (aux_sym_240 j b) = if i = j then cond j B A a b else 0) : M = aux_sym_151 A B := by
  ext a b
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
  simp only [aux_sym_151, submatrix_apply, Equiv.symm_apply_apply]
  rcases a with a | a <;> rcases b with b | b
  exacts [h false false a b, h false true a b, h true false a b, h true true a b]
theorem aux_eq_lem_2875 (A B : aux_sym_3628 (g + r)) : aux_sym_358 (aux_sym_2836 A B) = aux_sym_151 (aux_sym_358 A) (aux_sym_358 B) := eq_of_matrix_lem_852 fun i j a b => by
  rw [aux_sym_358, submatrix_apply, ← aux_sym_1124, ← aux_sym_1124, aux_eq_lem_5317]; cases j <;> rfl
theorem aux_eq_lem_13141 {A B : aux_sym_3628 (g + r)} (hA : A ∈ aux_sym_10858 g r) (hB : B ∈ aux_sym_10858 g r) : aux_sym_9323 (aux_sym_2836 A B) = aux_sym_151 (aux_sym_9323 A) (aux_sym_9323 B) := by
  have e1 : aux_sym_5578 (aux_sym_2836 A B) = aux_sym_151 (aux_sym_5578 A) (aux_sym_5578 B) := eq_of_matrix_lem_852 fun i j a b => by
    rw [aux_sym_5578, submatrix_apply, ← aux_sym_1124, ← aux_eq_lem_2584, aux_eq_lem_5317]; cases j <;> rfl
  have e2 : (aux_sym_2836 A B).submatrix (Fin.natAdd (g + g)) (Fin.natAdd (g + g)) =
      aux_sym_151 (A.submatrix (Fin.natAdd g) (Fin.natAdd g)) (B.submatrix (Fin.natAdd g) (Fin.natAdd g)) := eq_of_matrix_lem_852 fun i j a b => by
    rw [submatrix_apply, ← aux_eq_lem_2584, ← aux_eq_lem_2584, aux_eq_lem_5317]; cases j <;> rfl
  have aux_sym_7858 : aux_sym_267 (aux_sym_4028 (aux_sym_2836 A B)).toRows₂ = aux_sym_151 (aux_sym_267 (aux_sym_4028 A).toRows₂) (aux_sym_267 (aux_sym_4028 B).toRows₂) := by
    simp only [aux_sym_4028, toRows₂_fromRows]
    rw [aux_eq_lem_2875, e1, aux_lem_25868 _ _ im rfl, aux_lem_25868 _ _ im rfl, eq_of_matrix_lem_878 (A := (aux_sym_358 A).map im) (B := (aux_sym_358 B).map im) hA.2.2 hB.2.2,
      eq_of_matrix_lem_880, eq_of_matrix_lem_170, aux_sym_267, aux_lem_25868 _ _ ofReal rfl]
    rfl
  rw [aux_sym_9323, e1, e2, aux_sym_7858, eq_of_matrix_lem_391, eq_of_matrix_lem_391, eq_of_matrix_lem_880, eq_of_matrix_lem_880, eq_of_matrix_lem_794, eq_of_matrix_lem_111, eq_of_matrix_lem_794]
  rfl
theorem aux_eq_lem_9682 (lam : ℝ) (T : aux_sym_3628 ((g + g) + (r + r))) (j : Bool) :
    (up lam T).submatrix (aux_sym_9982 j) (aux_sym_9982 j) = up lam (T.submatrix (aux_sym_9982 j) (aux_sym_9982 j)) :=
  eq_of_matrix_lem_803 (fun i b => by simp [up, aux_sym_1124]) (fun i b => by simp [up, aux_sym_1124]) fun a b => by
    simp [up, aux_eq_lem_2584, Matrix.one_apply, aux_lem_20930]
theorem aux_eq_lem_11556 {R : Type} [Zero R] (A B : AuxNs196 (g + r) R) (i j : Bool) (p q : aux_sym_6975 (g + r)) :
    aux_sym_5776 A B (Sum.map (aux_sym_9982 i) (aux_sym_9982 i) p) (Sum.map (aux_sym_9982 j) (aux_sym_9982 j) q) = if i = j then cond j B A p q else 0 := by
  cases i <;> cases j <;> rcases p with p | p <;> rcases q with q | q <;> simp [aux_sym_5776, aux_sym_9982]
theorem aux_lem_9259 (A : Bool → AuxNs196 (g + r) ℤ) : aux_sym_8626 (aux_sym_5776 (A false) (A true)) = auxDef_4856 fun j => aux_sym_8626 (A j) :=
  aux_eq_lem_1493 fun i j p q => by
    have e : ∀ (j : Bool) (p : aux_sym_8611 g), Sum.map (Fin.castAdd (r + r)) (Fin.castAdd (r + r)) (aux_sym_180 j p) =
        Sum.map (aux_sym_9982 j) (aux_sym_9982 j) (Sum.map (Fin.castAdd r) (Fin.castAdd r) p) := by
      rintro j (p | p) <;> simp [aux_sym_1124]
    rw [aux_eq_lem_4567, aux_sym_8626, submatrix_apply, e, e, aux_eq_lem_11556]; cases j <;> rfl
theorem of_complex_lem_539 {B : ℝ} (h0 : 0 ≤ B) {A A' : AuxNs196 (g + r) ℂ} (h : aux_sym_5701 B A) (h' : aux_sym_5701 B A') : aux_sym_5701 B (aux_sym_5776 A A') := by
  have : aux_sym_5701 B (fromBlocks A 0 0 A') := by
    rintro (p | p) (q | q)
    exacts [h p q, norm_zero.trans_le h0, norm_zero.trans_le h0, h' p q]
  exact fun _ _ => this _ _
theorem aux_lem_18676 {G G' N : ℕ} {ι : Fin G' → Fin G} (hι : Function.Injective ι) {A : AuxNs196 G ℤ} (h : AuxNs1940 N A 1) :
    AuxNs1940 N (A.submatrix (Sum.map ι ι) (Sum.map ι ι)) 1 := fun p q => by
  simpa [Matrix.one_apply, (Sum.map_injective.2 ⟨hι, hι⟩).eq_iff] using h (Sum.map ι ι p) (Sum.map ι ι q)

def aux_decl_508 {G G' : ℕ} (ι : Fin G' → Fin G) (w : complexDef_360 G) : complexDef_360 G' := aux_sym_1184 ((sym w).submatrix ι ι)
theorem aux_lem_5282 {G : ℕ} (w : complexDef_360 G) : (sym w).IsSymm := by
  ext i j
  simp only [sym, transpose_apply, of_apply]
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2; rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2
theorem aux_eq_lem_1417 {G G' : ℕ} (ι : Fin G' → Fin G) (w : complexDef_360 G) : sym (aux_decl_508 ι w) = (sym w).submatrix ι ι :=
  aux_eq_lem_13595 ((aux_lem_5282 w).submatrix ι)
theorem complex_analytic_lem_134 {G G' : ℕ} (ι : Fin G' → Fin G) (w : complexDef_360 G) : AnalyticAt ℂ (aux_decl_508 ι) w := by
  refine AnalyticAt.pi fun a => ?_
  simp only [aux_decl_508, aux_sym_1184, sym, submatrix_apply, of_apply]
  split_ifs
  all_goals exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : aux_sym_5475.aux_sym_6959 G => ℂ) _).analyticAt w
theorem aux_lem_1065 {G G' : ℕ} {ι : Fin G' → Fin G} (hι : Function.Injective ι) : Set.MapsTo (aux_decl_508 ι) (aux_sym_7103 G) (aux_sym_7103 G') :=
  fun w hw => by show sym _ ∈ aux_sym_5808 G'; rw [aux_eq_lem_1417]; exact aux_mem_lem_2541 hι hw
theorem continuous_lem_28 {G : ℕ} : Continuous (sym : complexDef_360 G → aux_sym_3628 G) := (linearMapDef_78 G).continuous_of_finiteDimensional
def aux_sym_2184 (lam : ℝ) (w : complexDef_360 (g + r)) : complexDef_360 (g + r) := w + aux_sym_1184 (aux_sym_161 g (((lam : ℂ) * I) • (1 : aux_sym_3628 r)))
theorem aux_eq_lem_6991 (lam : ℝ) (w : complexDef_360 (g + r)) : sym (aux_sym_2184 lam w) = up lam (sym w) :=
  ((linearMapDef_78 _).map_add _ _).trans (congrArg (sym w + ·) (aux_eq_lem_13595 (aux_lem_21105 (of_complex_lem_378 _))))

section
variable {G : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (aux_sym_953 G d e)} {Γ : Subgroup (aux_sym_5458 G)}
theorem aux_lem_26754 (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_725 : aux_sym_5475.aux_sym_8014) (aux_sym_5150 : aux_sym_5475.auxDef_7665) (ht : auxDef_4982) (aux_sym_9236 : aux_sym_5475.aux_sym_10644) (mon : aux_sym_5475.auxDef_11167) (aux_sym_4147 : aux_sym_5475.subgroupComplexDef_7) (aux_sym_10256 : aux_sym_3740)
    (hc : MvpolySubgroupComplexStruct6 h S Γ) (cn : IsConnected S) (X : AuxStruct325 S Γ g) (aux_sym_9157 : ∀ γ : Γ, AuxNs1940 4 (X.π γ).1 1) :
    AuxStruct302 (fun _ => X.π) ((fun p _ => sym (X.pr p.2.1)) '' S) := by
  refine ⟨?_, ?_, cn.2.image _ (continuousOn_pi.2 fun _ => continuous_lem_28.comp_continuousOn fun p a =>
    (ContinuousAt.comp (f := fun p : aux_sym_953 G d e => p.2.1) (X.aux_sym_5420 p a).1.continuousAt (by fun_prop)).continuousWithinAt),
    fun _ => aux_sym_9157, fun _ _ Λ hΛ => ?_, fun _ => ?_⟩
  · rintro _ ⟨p, a, rfl⟩ _; exact (X.aux_sym_5420 p a).2
  · rintro γ _ ⟨p, a, rfl⟩
    exact ⟨_, hc.aux_sym_940 γ γ.2 p a, funext fun _ => (congrArg sym (X.aux_sym_2144 γ p a)).trans (aux_eq_lem_5690 aux_sym_4350 _ (X.aux_sym_5420 p a).2).symm⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact aux_mem_lem_1668 aux_sym_5150 ht aux_sym_9236 hc cn X Λ hΛ p hp q hq
  · obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := aux_eq_lem_3285 aux_sym_725 mon aux_sym_4147 aux_sym_10256 hc cn X
    refine ⟨Z, aux_sym_7014, ?_⟩
    rintro U hU _ ⟨p, hp, rfl⟩ x hx
    obtain ⟨s, c, u, v⟩ := aux_sym_619 p hp
    refine (v x).symm.subst (motive := (· ∈ U)) (sum_mem fun γ a => Submodule.smul_mem _ _ ?_)
    obtain ⟨δ, rfl⟩ := u γ a
    exact hU δ x hx
end

theorem complex_sum_eq_of_subgroup_lem {Γ : Subgroup (aux_sym_5458 (g + r))} {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ)
    (γ : Fin n → aux_sym_5458 (g + r)), (∀ i, γ i ∈ Γ) ∧ ∀ Y, auxDef_2505 Y → A * Y - Y * A = ∑ i, c i • (aux_sym_345 (γ i).1 * Y * aux_sym_345 (γ i)⁻¹.1 - Y))
    {D : AuxNs196 (g + r) ℂ} (hD : D ∈ aux_sym_2832.aux_sym_13 𝔩) : ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → Γ), ∀ Y, auxDef_2505 Y →
      D * aux_sym_2832.toC Y - aux_sym_2832.toC Y * D = ∑ i, c i • aux_sym_2832.toC (aux_sym_345 (γ i).1.1 * Y * aux_sym_345 (γ i)⁻¹.1.1 - Y) := by
  let Ψ : AuxNs196 (g + r) ℂ →ₗ[ℂ] {Y : AuxNs196 (g + r) ℚ // auxDef_2505 Y} → AuxNs196 (g + r) ℂ :=
    .pi fun Y => LinearMap.mulRight ℂ (aux_sym_2832.toC Y.1) - LinearMap.mulLeft ℂ (aux_sym_2832.toC Y.1)
  let φ : Γ → {Y : AuxNs196 (g + r) ℚ // auxDef_2505 Y} → AuxNs196 (g + r) ℂ := fun γ Y => aux_sym_2832.toC (aux_sym_345 γ.1.1 * Y.1 * aux_sym_345 γ⁻¹.1.1 - Y.1)
  obtain ⟨n, c, y, e⟩ := Submodule.mem_span_set'.1 (aux_lem_20155 (p := .span ℂ (Set.range φ)) Ψ hD (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨n, c, γ, u, v⟩ := h A hA
    have : Ψ (aux_sym_2832.toC A) = ∑ i, (c i : ℂ) • φ ⟨γ i, u i⟩ := funext fun Y => by
      have := congrArg (Rat.castHom ℂ).mapMatrix (v Y.1 Y.2)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      refine this.trans ?_
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext a b
      exact Rat.cast_mul _ _
    rw [this]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
  choose γ hγ using fun i => (y i).2
  refine ⟨n, c, γ, fun Y hY => (congrFun e ⟨Y, hY⟩).symm.trans ?_⟩
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [← hγ i]; rfl

theorem aux_le_lem_2460 (aux_sym_1247 : AuxNs459) (aux_sym_2347 : aux_sym_2883) (G : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ aux_sym_5808 G, ∀ τ' ∈ aux_sym_5808 G, ∀ (α α' κ : aux_sym_5458 G) (B K : ℝ),
    1 ≤ K → aux_sym_5701 B (aux_sym_822 (aux_sym_47 α.1 τ)) → aux_sym_5701 B (aux_sym_822 (aux_sym_47 α'.1 τ')) → Eqv K τ' (aux_sym_47 κ.1 τ) → aux_sym_5701 (C * B * K) (α' * κ * α⁻¹).1 := by
  obtain ⟨C, hC, E⟩ := aux_sym_2347 G
  have am : ∀ (γ : aux_sym_5458 G), ∀ τ ∈ aux_sym_5808 G, aux_sym_47 γ.1 τ ∈ aux_sym_5808 G := fun γ τ h => by
    rw [(aux_sym_1247 G).1]; exact (((aux_sym_1247 G).2.2.2 _ ((aux_sym_1247 G).2.1 γ).1).2 τ h).1
  refine ⟨C, hC, fun τ h τ' h' α α' κ B K hK aux_sym_8407 aux_sym_6691 e p q => ?_⟩
  have := ((E _ (am α τ h)).2.2.2 _ (am α' τ' h')).1 B K (aux_sym_2041 ℝ (α' * κ * α⁻¹)) (by linarith) aux_sym_8407 aux_sym_6691 (fun x => ?_) p q
  · rw [Int.norm_eq_abs]; exact this
  have a1 := (E τ h).1 α (aux_sym_2041 ℝ α⁻¹ *ᵥ x)
  rw [mulVec_mulVec, ← aux_eq_lem_12344, mul_inv_cancel, aux_eq_lem_1697, one_mulVec] at a1
  rw [aux_eq_lem_12344, aux_eq_lem_12344, ← mulVec_mulVec, ← mulVec_mulVec, (E τ' h').1, a1]
  have a2 : aux_decl_70 τ' _ ≤ K * aux_decl_70 (aux_sym_47 κ.1 τ) _ := (e (aux_sym_2041 ℝ κ *ᵥ aux_sym_2041 ℝ α⁻¹ *ᵥ x)).2
  rw [(E τ h).1] at a2
  exact a2.trans (mul_le_mul_of_nonneg_right (by nlinarith) (aux_le_lem_4109 τ h _))

end aux_sym_2832.aux_sym_7288
