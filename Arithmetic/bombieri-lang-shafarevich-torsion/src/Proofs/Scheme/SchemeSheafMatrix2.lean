module
public import Proofs.MvPolynomial.MvpolyMatrixDet65

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open CategoryTheory AlgebraicGeometry Opposite

namespace AuxNs6036

variable {F : Type} [Field F]

private def ringHomDef_45 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (hP : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R :=
  (P.appLE U ⊤ hP ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

private lemma eq_of_scheme_lem_366 {R : Type} [CommRing R] {Y : Scheme}
    (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (hP : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    aux_sym_3936 P U s = ringHomDef_45 P U hP s := by
  simp only [aux_sym_3936, hP, ↓reduceDIte]
  rfl

private lemma eq_of_scheme_lem_292 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U W : Y.Opens} (hWU : W ≤ U) (hW : ⊤ ≤ P ⁻¹ᵁ W) (s : Γ(Y, U)) :
    aux_sym_3936 P W (Y.presheaf.map (homOfLE hWU).op s) = aux_sym_3936 P U s := by
  rw [eq_of_scheme_lem_366 P W hW, eq_of_scheme_lem_366 P U (hW.trans
    ((TopologicalSpace.Opens.map P.base).map (homOfLE hWU)).le)]
  have hc : Y.presheaf.map (homOfLE hWU).op ≫ P.appLE W ⊤ hW = P.appLE U ⊤
      (hW.trans ((TopologicalSpace.Opens.map P.base).map (homOfLE hWU)).le) :=
    Scheme.Hom.map_appLE _ _ _
  simp only [ringHomDef_45, ← hc]
  rfl

private def schemeDef_138 (A : AuxNs6036 F) (W : A.toOver.left.Opens) (a : F) :
    Γ(A.toOver.left, W) :=
  A.toOver.left.presheaf.map (homOfLE le_top).op
    (A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a))

private lemma alg_hom_lem_81 (A : AuxNs6036 F) (W : A.toOver.left.Opens) [Nonempty W]
    (a : F) : A.toOver.left.germToFunctionField W (schemeDef_138 A W a) =
      algebraMap F A.auxDef_212 a := by
  rw [schemeDef_138, RingHom.algebraMap_toAlgebra]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

private lemma eq_of_ring_hom_complex_lem_54 (A : AuxNs6036 F) {σ : F →+* ℂ}
    (P : schemeDef_53 σ ⟶ A.toOver) (W : A.toOver.left.Opens) (hW : ⊤ ≤ P.left ⁻¹ᵁ W)
    (a : F) : aux_sym_3936 P.left W (schemeDef_138 A W a) = σ a := by
  rw [schemeDef_138, eq_of_scheme_lem_292 _ _ hW, eq_of_scheme_lem_366 _ ⊤ le_top]
  have hw := Over.w P
  simp only [ringHomDef_45, CommRingCat.hom_comp, RingHom.comp_apply]
  have key : ∀ e, P.left.appLE ⊤ ⊤ e = P.left.appTop :=
    fun _ => Scheme.Hom.appLE_eq_app _
  have hc : A.toOver.hom.appTop ≫ P.left.appTop =
      (Spec.map (CommRingCat.ofHom σ)).appTop := by
    rw [← Scheme.Hom.comp_appTop, hw]
    rfl
  erw [key]
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Category.assoc, hc,
    Scheme.ΓSpecIso_naturality]
  simp

private lemma le_of_scheme_finset_lem_2 {X Y : Scheme} (g : X ⟶ Y) {ι : Type} (s : Finset ι)
    (U : ι → Y.Opens) (h : ∀ i ∈ s, ⊤ ≤ g ⁻¹ᵁ U i) : ⊤ ≤ g ⁻¹ᵁ s.inf U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.inf_insert]
    exact le_inf (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma aux_lem_481 (A : AuxNs6036 F) {U W : A.toOver.left.Opens} [Nonempty U]
    [Nonempty W] (hWU : W ≤ U) (s : Γ(A.toOver.left, U)) :
    A.toOver.left.germToFunctionField W (A.toOver.left.presheaf.map (homOfLE hWU).op s) =
      A.toOver.left.germToFunctionField U s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ _

private lemma sum_eq_of_ring_hom_alg_hom_lem (A : AuxNs6036 F) {σ : F →+* ℂ} {m : ℕ}
    (Q : schemeDef_53 σ ⟶ A.toOver) {f : A.auxDef_212} {e : Fin m → A.auxDef_212}
    (a : Fin m → F) (hf : f = ∑ k, algebraMap F A.auxDef_212 (a k) * e k)
    {U : A.toOver.left.Opens} [Nonempty U] {s : Γ(A.toOver.left, U)}
    (hs : A.toOver.left.germToFunctionField U s = f) (hQ : ⊤ ≤ Q.left ⁻¹ᵁ U)
    {aux_sym_744 : Fin m → A.toOver.left.Opens} [∀ k, Nonempty (aux_sym_744 k)] {aux_sym_9323 : ∀ k, Γ(A.toOver.left, aux_sym_744 k)}
    (hss : ∀ k, A.toOver.left.germToFunctionField (aux_sym_744 k) (aux_sym_9323 k) = e k)
    (h_step_17065 : ∀ k, ⊤ ≤ Q.left ⁻¹ᵁ aux_sym_744 k) :
    aux_sym_3936 Q.left U s = ∑ k, σ (a k) * aux_sym_3936 Q.left (aux_sym_744 k) (aux_sym_9323 k) := by
  let W : A.toOver.left.Opens := U ⊓ Finset.univ.inf aux_sym_744
  have hWU : W ≤ U := inf_le_left
  have h_step_15942 : ∀ k, W ≤ aux_sym_744 k := fun k => inf_le_right.trans (Finset.inf_le (Finset.mem_univ k))
  have hQW : ⊤ ≤ Q.left ⁻¹ᵁ W :=
    le_inf hQ (le_of_scheme_finset_lem_2 _ _ _ fun k _ => h_step_17065 k)
  obtain ⟨x₀⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
  have : Nonempty W := ⟨⟨Q.left.base x₀, hQW (by simp)⟩⟩
  have hd : A.toOver.left.presheaf.map (homOfLE hWU).op s -
      ∑ k, schemeDef_138 A W (a k) * A.toOver.left.presheaf.map (homOfLE (h_step_15942 k)).op (aux_sym_9323 k) = 0 := by
    apply A.toOver.left.germToFunctionField_injective W
    rw [map_sub, map_sum, map_zero, aux_lem_481, hs, hf, sub_eq_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, alg_hom_lem_81, aux_lem_481, hss]
  have aux_sym_6589 := congrArg (ringHomDef_45 Q.left W hQW) hd
  rw [map_sub, map_sum, map_zero, sub_eq_zero] at aux_sym_6589
  rw [← eq_of_scheme_lem_292 Q.left hWU hQW, eq_of_scheme_lem_366 Q.left W hQW, aux_sym_6589]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, ← eq_of_scheme_lem_366 _ _ hQW, ← eq_of_scheme_lem_366 _ _ hQW,
    eq_of_scheme_lem_292 _ _ hQW, eq_of_ring_hom_complex_lem_54 _ _ _ hQW]

private lemma sum_of_complex_lem_33 (A : AuxNs6036 F) {σ : F →+* ℂ} {n m : ℕ}
    (ψ : (Fin n → ℂ) → A.aux_decl_252 σ) {V : Set (Fin n → ℂ)} {f : A.auxDef_212}
    {h : (Fin n → ℂ) → ℂ} {e : Fin m → A.auxDef_212} {he : Fin m → (Fin n → ℂ) → ℂ}
    (a : Fin m → F) (hf : f = ∑ k, algebraMap F A.auxDef_212 (a k) * e k)
    (aux_sym_9083 : A.AuxNs5367 ψ f h V) (aux_sym_9913 : ∀ k, A.AuxNs5367 ψ (e k) (he k) V) :
    ∀ z ∈ V, h z = ∑ k, σ (a k) * he k z := by
  intro z hz
  obtain ⟨U, hU, s, hs, aux_sym_4750⟩ := aux_sym_9083
  choose aux_sym_744 hUs aux_sym_9323 hss h_step_2506 using aux_sym_9913
  rw [(aux_sym_4750 z hz).2]
  simp only [fun k => (h_step_2506 k z hz).2]
  exact sum_eq_of_ring_hom_alg_hom_lem A (Additive.toMul (ψ z)) a hf hs (aux_sym_4750 z hz).1 hss
    fun k => (h_step_2506 k z hz).1

end AuxNs6036

open AuxNs6036

private lemma of_complex_lem_62 (hI : matrixDetLinIndepDef_9) (F : Type)
    [Field F] (A : AuxNs6036 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.aux_decl_252 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ) (hM : 0 < M) (hu : complex_deriv_aux t u)
    (hN : N.det ≠ 0) :
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.auxDef_212) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) →
      (∀ k, A.AuxNs5367 (A.aux_sym_7692 u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, f k = 0 := by
  let := σ.toAlgebra
  intro n
  induction n with
  | zero => intro c f h V _ _ _ _ _ k; exact k.elim0
  | succ n ih =>
    intro c f h V hV aux_sym_8036 hc hf hsum
    by_cases hfi : LinearIndependent F f
    · exact absurd (hI F A σ U t u N M hM hu hN (n + 1) c f h V hV aux_sym_8036 hfi hf hsum 0)
        (hc.ne_zero 0)
    obtain ⟨g, hg, i, hgi⟩ := Fintype.not_linearIndependent_iff.mp hfi
    let b : Fin n → F := fun j => -g (i.succAbove j) / g i
    have hfi' : f i = ∑ j, algebraMap F A.auxDef_212 (b j) * f (i.succAbove j) := by
      rw [Fin.sum_univ_succAbove _ i] at hg
      have h1 : g i • f i = -∑ j, g (i.succAbove j) • f (i.succAbove j) :=
        eq_neg_of_add_eq_zero_left hg
      rw [← inv_smul_smul₀ hgi (f i), h1, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, ← neg_smul, Algebra.smul_def]
      congr 2
      simp only [b]
      ring
    have hfv := sum_of_complex_lem_33 A _ b hfi' (hf i) fun j => hf (i.succAbove j)
    let c' : Fin n → ℂ := fun j => c (i.succAbove j) + σ (b j) * c i
    have hsum' : ∀ z ∈ V, ∑ j, c' j * h (i.succAbove j) z = 0 := by
      intro z hz
      have h2 := hsum z hz
      rw [Fin.sum_univ_succAbove _ i, hfv z hz, Finset.mul_sum] at h2
      rw [← h2, add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [c']
      ring
    have hc' : LinearIndependent F c' := by
      refine Fintype.linearIndependent_iff.mpr fun μ hμ j => ?_
      let ν : Fin (n + 1) → F := Fin.insertNth i (∑ j, μ j * b j) μ
      have key : ∑ k, ν k • c k = ∑ j, μ j • c' j := by
        rw [Fin.sum_univ_succAbove _ i]
        simp only [ν, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, c',
          Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_sum, map_mul, mul_add,
          Finset.sum_add_distrib, Finset.sum_mul]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hμ] at key
      have h3 := Fintype.linearIndependent_iff.mp hc ν key (i.succAbove j)
      simpa [ν] using h3
    have ih' := ih c' (fun j => f (i.succAbove j)) (fun j => h (i.succAbove j)) V hV aux_sym_8036 hc'
      (fun j => hf (i.succAbove j)) hsum'
    intro k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · rw [hfi']
      simp [ih']
    · exact ih' j

theorem aux_lem_9902 : auxDef_4579 :=
  fun hI F _ A σ U t u N M hM hu hN => of_complex_lem_62 hI F A σ U t u N M hM hu hN

end aux_sym_5167.aux_sym_6953
