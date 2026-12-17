import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixTraceDefs
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_5475.aux_sym_8961
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def matrixLinearMapDef_5 (R : Type) [Field R] : aux_sym_8656 g r R →ₗ[R] aux_sym_8656 g r R →ₗ[R] AuxNs4330 r R := LinearMap.mk₂ R aux_sym_6869
  (fun a b c => by simp only [aux_sym_6869, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [aux_sym_6869, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [aux_sym_6869, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [aux_sym_6869, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem aux_eq_lem_14275 {R : Type} [Field R] (x y : aux_sym_8656 g r R) : matrixLinearMapDef_5 R x y = aux_sym_6869 x y := rfl
theorem aux_eq_lem_1383 {R : Type} [Field R] (x y : aux_sym_8656 g r R) : aux_sym_6869 x y = -aux_sym_6869 y x := (neg_sub _ _).symm
theorem aux_eq_zero_lem_964 {R : Type} [Field R] (x : aux_sym_8656 g r R) : aux_sym_6869 x x = 0 := sub_self _
theorem aux_eq_lem_3513 (R : Type) [CommRing R] (γ δ : aux_sym_5458 g) : aux_sym_2041 R (γ * δ) = aux_sym_2041 R γ * aux_sym_2041 R δ :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem aux_eq_lem_1694 (R : Type) [CommRing R] : aux_sym_2041 R (1 : aux_sym_5458 g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem sum_eq_lem_953 {K m n V : Type} [Field K] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [AddCommGroup V]
    [Module K V] (μ : Matrix m n K →ₗ[K] V) (x : Matrix m n K) :
    μ x = ∑ a : m × n, x a.1 a.2 • μ (single a.1 a.2 1) := by
  conv_lhs => rw [matrix_eq_sum_single x]
  simp only [Fintype.sum_prod_type, map_sum, ← map_smul, smul_single, smul_eq_mul, mul_one]

theorem aux_lem_20990 {K V : Type} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V) :
    ∃ P : V →ₗ[K] V, (∀ x, P x ∈ W) ∧ ∀ x ∈ W, P x = x := by
  obtain ⟨f, hf⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  exact ⟨W.subtype ∘ₗ f, fun x => (f x).2, fun x hx => congrArg Subtype.val (LinearMap.congr_fun hf ⟨x, hx⟩)⟩

section
variable {Γ : Type} [Group Γ] {π : Γ →* aux_sym_5458 g}

omit [Group Γ] in
theorem aux_sym_5526 {S ι : Type} [Fintype ι] [SetLike S (Γ → ℚ)] [AddSubmonoidClass S (Γ → ℚ)] {A : S} {f : ι → Γ → ℚ}
    (h : ∀ i, f i ∈ A) : (fun γ => ∑ i, f i γ) ∈ A := by
  have h1 := sum_mem (S := A) (t := Finset.univ) fun i _ => h i
  rwa [Finset.sum_fn] at h1
theorem aux_mem_lem_346 (a : ℚ) : (fun _ => a) ∈ aux_decl_4 π := (aux_decl_4 π).algebraMap_mem a
theorem aux_lem_11858 {f f' : Γ → ℚ} (h : f ∈ aux_decl_4 π) (h' : f' ∈ aux_decl_4 π) : (fun γ => f γ * f' γ) ∈ aux_decl_4 π := mul_mem h h'
theorem aux_lem_10668 {f f' : Γ → ℚ} (h : f ∈ aux_decl_4 π) (h' : f' ∈ aux_decl_4 π) : (fun γ => f γ + f' γ) ∈ aux_decl_4 π := add_mem h h'
theorem aux_lem_27638 {f f' : Γ → ℚ} (h : f ∈ aux_decl_4 π) (h' : f' ∈ aux_decl_4 π) : (fun γ => f γ - f' γ) ∈ aux_decl_4 π := sub_mem h h'
theorem aux_sym_7896 {S : Type} [SetLike S (Γ → ℚ)] {A : S} {f f' : Γ → ℚ} (h : f ∈ A) (e : ∀ γ, f' γ = f γ) : f' ∈ A :=
  (funext e : f' = f) ▸ h
def aux_sym_2554 (π : Γ →* aux_sym_5458 g) {m n : Type} (x : Γ → Matrix m n ℚ) : Prop := ∀ i j, (fun γ => x γ i j) ∈ aux_decl_4 π
theorem aux_lem_28389 : aux_sym_2554 π fun γ => aux_sym_2041 ℚ (π γ) := fun i j => Algebra.subset_adjoin ⟨(i, j), rfl⟩
theorem of_matrix_lem_124 {m n : Type} (x : Matrix m n ℚ) : aux_sym_2554 π fun _ => x := fun _ _ => aux_mem_lem_346 _
theorem aux_sym_2554.mul {m n k : Type} [Fintype n] {x : Γ → Matrix m n ℚ} {y : Γ → Matrix n k ℚ} (h : aux_sym_2554 π x) (h' : aux_sym_2554 π y) :
    aux_sym_2554 π fun γ => x γ * y γ := fun i j => aux_sym_5526 fun l => aux_lem_11858 (h i l) (h' l j)
theorem aux_sym_2554.aux_sym_425 {m n : Type} [Fintype m] [Fintype n] {x : Γ → Matrix m n ℚ} (h : aux_sym_2554 π x)
    {μ : Γ → Matrix m n ℚ →ₗ[ℚ] ℚ} (hμ : ∀ y, (fun γ => μ γ y) ∈ aux_decl_4 π) : (fun γ => μ γ (x γ)) ∈ aux_decl_4 π := by
  classical
  exact aux_sym_7896 (aux_sym_5526 fun a : m × n => aux_lem_11858 (h a.1 a.2) (hμ (single a.1 a.2 1))) fun γ => sum_eq_lem_953 _ _
theorem aux_sym_2554.aux_sym_378 {m n : Type} [Fintype m] [Fintype n] {x : Γ → Matrix m n ℚ} (h : aux_sym_2554 π x)
    (μ : Matrix m n ℚ →ₗ[ℚ] ℚ) : (fun γ => μ (x γ)) ∈ aux_decl_4 π := h.aux_sym_425 (μ := fun _ => μ) fun _ => aux_mem_lem_346 _

theorem sum_eq_lem_51 {f : Γ → ℚ} (hf : f ∈ aux_decl_4 π) : ∃ (ι : Type) (_ : Fintype ι) (u w : ι → Γ → ℚ),
    (∀ k, u k ∈ aux_decl_4 π ∧ w k ∈ aux_decl_4 π) ∧ ∀ γ δ, f (γ * δ) = ∑ k, u k γ * w k δ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨aux_sym_8611 g, inferInstance, fun k γ => aux_sym_2041 ℚ (π γ) a.1 k, fun k γ => aux_sym_2041 ℚ (π γ) k a.2,
      fun k => ⟨aux_lem_28389 _ _, aux_lem_28389 _ _⟩, fun γ δ => by
        rw [← Matrix.mul_apply, ← aux_eq_lem_3513, ← map_mul]; rfl⟩
  | algebraMap a =>
    exact ⟨Unit, inferInstance, fun _ _ => a, fun _ _ => 1, fun _ => ⟨aux_mem_lem_346 _, aux_mem_lem_346 _⟩, fun γ δ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨ι, _, u, w, h1, h2⟩ := hx
    obtain ⟨ι', _, u', w', h_step_48525, h2'⟩ := hy
    refine ⟨ι ⊕ ι', inferInstance, Sum.elim u u', Sum.elim w w', ?_, fun γ δ => ?_⟩
    · rintro (k | k)
      exacts [h1 k, h_step_48525 k]
    · rw [Fintype.sum_sum_type, Pi.add_apply, h2, h2']; rfl
  | mul x y _ _ hx hy =>
    obtain ⟨ι, _, u, w, h1, h2⟩ := hx
    obtain ⟨ι', _, u', w', h_step_48525, h2'⟩ := hy
    refine ⟨ι × ι', inferInstance, fun k γ => u k.1 γ * u' k.2 γ, fun k γ => w k.1 γ * w' k.2 γ,
      fun k => ⟨aux_lem_11858 (h1 _).1 (h_step_48525 _).1, aux_lem_11858 (h1 _).2 (h_step_48525 _).2⟩, fun γ δ => ?_⟩
    rw [Fintype.sum_prod_type, Pi.mul_apply, h2, h2', Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem aux_mem_lem_1019 {f : Γ → ℚ} (hf : f ∈ aux_decl_4 π) (δ : Γ) : (fun γ => f (γ * δ)) ∈ aux_decl_4 π :=
  let ⟨_, _, _, _, h1, h2⟩ := sum_eq_lem_51 hf
  aux_sym_7896 (aux_sym_5526 fun k => aux_lem_11858 (h1 k).1 (aux_mem_lem_346 _)) fun γ => h2 γ δ
theorem aux_mem_lem_1687 {f : Γ → ℚ} (hf : f ∈ aux_decl_4 π) (δ : Γ) : (fun γ => f (δ * γ)) ∈ aux_decl_4 π :=
  let ⟨_, _, _, _, h1, h2⟩ := sum_eq_lem_51 hf
  aux_sym_7896 (aux_sym_5526 fun k => aux_lem_11858 (aux_mem_lem_346 _) (h1 k).2) fun γ => h2 δ γ
theorem aux_lem_13236 {f : Γ → ℚ} (hf : f ∈ aux_decl_4 π) : (fun γ => f γ⁻¹) ∈ aux_decl_4 π := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have h : aux_sym_2554 π fun γ => (-J (Fin g) ℤ).map (Int.castRingHom ℚ) * (aux_sym_2041 ℚ (π γ))ᵀ *
        (J (Fin g) ℤ).map (Int.castRingHom ℚ) :=
      ((of_matrix_lem_124 _).mul fun i j => aux_lem_28389 j i).mul (of_matrix_lem_124 _)
    refine aux_sym_7896 (h a.1 a.2) fun γ => ?_
    have e : (aux_sym_2041 ℚ (π γ))ᵀ = ((π γ).1ᵀ).map (Int.castRingHom ℚ) := rfl
    beta_reduce
    rw [e, ← Matrix.map_mul, ← Matrix.map_mul, ← SymplecticGroup.coe_inv, ← map_inv]
    rfl
  | algebraMap a => exact aux_mem_lem_346 a
  | add x y _ _ hx hy => exact aux_lem_10668 hx hy
  | mul x y _ _ hx hy => exact aux_lem_11858 hx hy
end

theorem co : aux_sym_9716 := fun _ _ _ _ f hf => by
  refine ⟨aux_lem_13236 hf, fun δ δ' => aux_mem_lem_1687 (aux_mem_lem_1019 hf δ') δ, ?_⟩
  obtain ⟨ι, _, u, w, h1, h2⟩ := sum_eq_lem_51 hf
  exact ⟨_, u ∘ (Fintype.equivFin ι).symm, w ∘ (Fintype.equivFin ι).symm, fun k => h1 _, fun γ δ => by
    rw [h2, ← Equiv.sum_comp (Fintype.equivFin ι).symm]; rfl⟩

theorem aux_lem_11638 : submoduleSumDef_3 := by
  intro g Γ _ π 𝒩 ι _ m t hmul hR hm hs δ₀
  classical
  choose κ _ u w h1 h2 using fun a => sum_eq_lem_51 (hm a).1
  let Φ : ((Σ a, κ a) → ℚ) →ₗ[ℚ] Γ → ℚ := Fintype.linearCombination ℚ fun i γ => u i.1 i.2 γ * t i.1 γ
  have hΦ : ∀ δ γ, Φ (fun i => w i.1 i.2 δ) γ = ∑ a, m a (γ * δ) * t a γ := fun δ γ => by
    simp only [Φ, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h2, Finset.sum_mul,
      Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨P, hP1, hP2⟩ := aux_lem_20990 (𝒩.comap Φ)
  have hw : ∀ δ, (fun i : Σ a, κ a => w i.1 i.2 δ) ∈ 𝒩.comap Φ := fun δ =>
    aux_sym_7896 (A := 𝒩) (𝒩.sub_mem (hR _ hs δ) (aux_sym_5526 fun a => hmul _ (aux_mem_lem_1019 (hm a).1 δ) _ ((hm a).2 δ))) fun γ => by
      rw [hΦ, Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by rw [Pi.mul_apply]; ring
  refine aux_sym_7896 (aux_sym_5526 fun i : Σ a, κ a => hmul _ (aux_lem_13236 (aux_mem_lem_1019 (h1 i.1 i.2).2 δ₀)) _
    (hP1 (Pi.single i 1))) fun γ => ?_
  have h3 := hΦ (γ⁻¹ * δ₀) γ
  rw [mul_inv_cancel_left, ← hP2 _ (hw _), pi_eq_sum_univ' (fun i : Σ a, κ a => w i.1 i.2 (γ⁻¹ * δ₀))] at h3
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
  exact h3.symm

theorem aux_sym_10413 : submoduleLinearMapDef_7 := by
  intro g r Γ _ π b K hM hb h
  obtain ⟨P, hP1, hP2⟩ := aux_lem_20990 K
  obtain ⟨s, t, ht, hs⟩ := hM (Set.range fun (a : aux_sym_6975 g × Fin r) γ => (b γ - P (b γ)) a.1 a.2) (Set.finite_range _) (by
    rintro _ ⟨a, rfl⟩
    exact h (entryLinearMap ℚ ℚ a.1 a.2 ∘ₗ (LinearMap.id - P)) fun x hx => by simp [hP2 x hx])
  refine ⟨∑ δ ∈ s, t δ • b δ, fun γ => ?_⟩
  have e1 : b γ + aux_sym_2041 ℚ (π γ) * ∑ δ ∈ s, t δ • b δ = ∑ δ ∈ s, t δ • b (γ * δ) := by
    simp only [hb, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ht, one_smul, Matrix.mul_sum, Matrix.mul_smul]
  have e2 : ∑ δ ∈ s, t δ • (b (γ * δ) - P (b (γ * δ))) = ∑ δ ∈ s, t δ • (b δ - P (b δ)) := by
    ext i j
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hs _ ⟨(i, j), rfl⟩ γ
  simp only [smul_sub, Finset.sum_sub_distrib] at e2
  rw [e1, sub_eq_sub_iff_sub_eq_sub.1 e2]
  exact K.sub_mem (K.sum_mem fun _ _ => K.smul_mem _ (hP1 _)) (K.sum_mem fun _ _ => K.smul_mem _ (hP1 _))

section
variable {Γ : Type} [Group Γ] {π : Γ →* aux_sym_5458 g} {b : Γ → aux_sym_8656 g r ℚ} {c : Γ → AuxNs4330 r ℚ} {B : Submodule ℚ (aux_sym_8656 g r ℚ)}
  {L : Sub r}

theorem aux_sym_8164 (A : SubmoduleStruct4 π b c B L) {μ : Γ → aux_sym_8656 g r ℚ →ₗ[ℚ] ℚ} (hμ : ∀ x, (fun γ => μ γ x) ∈ aux_decl_4 π)
    (h : (fun γ => μ γ (b γ)) ∈ aux_decl_4 π) (δ : Γ) : ∀ x ∈ B, μ δ x = 0 := by
  have e : ∀ γ δ, μ δ (b γ) = ∑ a : aux_sym_6975 g × Fin r, μ δ (single a.1 a.2 1) * b γ a.1 a.2 := fun γ δ => by
    rw [sum_eq_lem_953]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine A.aux_sym_6447 _ (aux_sym_7896 (A := Subalgebra.toSubmodule (aux_decl_4 π)) (aux_lem_11638 g Γ π _ (aux_sym_6975 g × Fin r)
    (fun a γ => μ γ (single a.1 a.2 1)) (fun a γ => b γ a.1 a.2) (fun f hf n hn => (aux_decl_4 π).mul_mem hf hn)
    (fun n hn δ => aux_mem_lem_1019 hn δ) (fun a => ⟨hμ _, fun δ => ?_⟩) (aux_sym_7896 h fun γ => (e γ γ).symm) δ) fun γ => e γ δ)
  exact aux_sym_7896 ((aux_lem_28389.mul (of_matrix_lem_124 (b δ))) a.1 a.2) fun γ => by rw [A.aux_sym_7843.aux_sym_1517, Matrix.add_apply, add_sub_cancel_left]

theorem aux_lem_30394 (A : SubmoduleStruct4 π b c B L) (l : AuxNs4330 r ℚ →ₗ[ℚ] ℚ) (q : aux_sym_8656 g r ℚ →ₗ[ℚ] aux_sym_8656 g r ℚ →ₗ[ℚ] ℚ)
    {ν : Γ → aux_sym_8656 g r ℚ →ₗ[ℚ] ℚ} {n : Γ → ℚ} (hν : ∀ x, (fun γ => ν γ x) ∈ aux_decl_4 π) (hn : n ∈ aux_decl_4 π)
    (h : ∀ γ, l (c γ) + q (b γ) (b γ) = ν γ (b γ) + n γ) : (∀ S ∈ L, l S = 0) ∧ ∀ x ∈ B, q x x = 0 := by
  obtain ⟨β, hβ⟩ : ∃ β : aux_sym_8656 g r ℚ →ₗ[ℚ] aux_sym_8656 g r ℚ →ₗ[ℚ] ℚ, ∀ x y, β x y = 2⁻¹ * l (aux_sym_6869 x y) + q x y + q y x :=
    ⟨(2⁻¹ : ℚ) • (matrixLinearMapDef_5 ℚ).compr₂ l + q + q.flip, fun _ _ => rfl⟩
  have hy : ∀ δ, aux_sym_2554 π fun γ => aux_sym_2041 ℚ (π γ) * b δ := fun δ => aux_lem_28389.mul (of_matrix_lem_124 _)
  have h1 : ∀ δ, ∀ x ∈ B, β x (b δ) = ν δ x - ν 1 x := by
    intro δ x hx
    have h2 := aux_sym_8164 A (μ := fun γ => β.flip (aux_sym_2041 ℚ (π γ) * b δ) - ν (γ * δ) + ν γ)
      (fun x => aux_lem_10668 (aux_lem_27638 ((hy δ).aux_sym_378 (β x)) (aux_mem_lem_1019 (hν x) δ)) (hν x))
      (aux_sym_7896 (aux_lem_27638 (aux_lem_27638 (aux_lem_10668 ((hy δ).aux_sym_425 (μ := fun γ => ν (γ * δ)) fun x => aux_mem_lem_1019 (hν x) δ)
        (aux_lem_27638 (aux_mem_lem_1019 hn δ) hn)) (aux_mem_lem_346 (l (c δ))))
        ((hy δ).aux_sym_425 (μ := fun γ => q (aux_sym_2041 ℚ (π γ) * b δ)) fun x => (hy δ).aux_sym_378 (q.flip x))) fun γ => by
        have e1 := h (γ * δ)
        have e2 := h γ
        rw [A.aux_sym_7843.aux_sym_828, A.aux_sym_7843.aux_sym_1517] at e1
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.flip_apply, hβ,
          smul_eq_mul] at e1 ⊢
        linarith) 1 x hx
    simp only [map_one, aux_eq_lem_1694, Matrix.one_mul, one_mul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.flip_apply] at h2
    linarith
  have h2 : ∀ x ∈ B, ∀ y ∈ B, β x y = 0 := fun x hx =>
    A.aux_sym_6447 _ (aux_sym_7896 (aux_lem_27638 (hν x) (aux_mem_lem_346 (ν 1 x))) fun δ => h1 δ x hx)
  have h3 : ∀ x ∈ B, q x x = 0 := fun x hx => by
    have := h2 x hx x hx
    rw [hβ, aux_eq_zero_lem_964, map_zero] at this
    linarith
  have h4 : ∀ x ∈ B, ∀ y ∈ B, l (aux_sym_6869 x y) = 0 := fun x hx y hy => by
    have e1 := h2 x hx y hy
    have e2 := h2 y hy x hx
    rw [hβ] at e1 e2
    rw [aux_eq_lem_1383 y x, map_neg] at e2
    linarith
  have h5 : ∀ γ, l (c γ) = ν 1 (b γ) + n γ := fun γ => by
    have e1 := h γ
    have e2 := h1 γ _ (A.mem γ).1
    rw [h2 _ (A.mem γ).1 _ (A.mem γ).1] at e2
    rw [h3 _ (A.mem γ).1] at e1
    linarith
  have aux_sym_10106 : ∀ γ δ, ν 1 (aux_sym_2041 ℚ (π γ) * b δ) - ν 1 (b δ) = n γ + n δ - n (γ * δ) := fun γ δ => by
    have e1 := h5 (γ * δ)
    rw [A.aux_sym_7843.aux_sym_828, A.aux_sym_7843.aux_sym_1517, map_add, map_add, map_add, map_smul, h4 _ (A.mem γ).1 _ (A.aux_sym_472 γ _ (A.mem δ).1),
      smul_zero, h5, h5] at e1
    linarith
  have h7 : ∀ γ δ, n (γ * δ) = n γ + n δ := fun γ δ => by
    have e1 : ν 1 (aux_sym_2041 ℚ (π γ) * b δ) - ν 1 (b δ) = 0 :=
      A.aux_sym_6447 (ν 1 ∘ₗ mulLeftLinearMap (Fin r) ℚ (aux_sym_2041 ℚ (π γ)) - ν 1)
        (aux_sym_7896 (aux_lem_27638 (aux_lem_10668 (aux_mem_lem_346 (n γ)) hn) (aux_mem_lem_1687 hn γ)) fun δ => aux_sym_10106 γ δ) _ (A.mem δ).1
    linarith [aux_sym_10106 γ δ]
  obtain ⟨s, t, ht, hs⟩ := A.mean {n} (Set.finite_singleton _) (Set.singleton_subset_iff.2 hn)
  refine ⟨A.aux_sym_9757 l (-ν 1) h4 fun γ => ?_, h3⟩
  have e1 := hs n rfl γ
  simp only [h7, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ht] at e1
  rw [h5, LinearMap.neg_apply]
  linarith

def aux_sym_10678 (π : Γ →* aux_sym_5458 g) (b : Γ → aux_sym_8656 g r ℚ) : Submodule ℚ (Γ → ℚ) where
  carrier := {f | ∃ ν : Γ → aux_sym_8656 g r ℚ →ₗ[ℚ] ℚ, (∀ x, (fun γ => ν γ x) ∈ aux_decl_4 π) ∧
    ∃ n ∈ aux_decl_4 π, ∀ γ, f γ = ν γ (b γ) + n γ}
  zero_mem' := ⟨0, fun _ => aux_mem_lem_346 0, 0, zero_mem _, fun _ => by simp⟩
  add_mem' := fun ⟨ν, h1, n, h2, h3⟩ ⟨ν', h_step_48525, n', h2', h_step_54981⟩ =>
    ⟨ν + ν', fun x => aux_lem_10668 (h1 x) (h_step_48525 x), n + n', add_mem h2 h2', fun γ => by
      simp only [Pi.add_apply, LinearMap.add_apply, h3, h_step_54981]; ring⟩
  smul_mem' := fun a _ ⟨ν, h1, n, h2, h3⟩ =>
    ⟨a • ν, fun x => aux_lem_11858 (aux_mem_lem_346 a) (h1 x), a • n, (aux_decl_4 π).smul_mem h2 a, fun γ => by
      simp only [Pi.smul_apply, LinearMap.smul_apply, h3, smul_add]⟩
end

theorem aux_sym_377 : auxDef_13858 := by
  intro g r Γ _ π b c B L A l q μ m hl hq hμ hm h
  have hy : ∀ δ, aux_sym_2554 π fun γ => aux_sym_2041 ℚ (π γ) * b δ := fun δ => aux_lem_28389.mul (of_matrix_lem_124 _)
  let mm : (Fin r × Fin r) ⊕ (aux_sym_6975 g × Fin r) × (aux_sym_6975 g × Fin r) → Γ → ℚ :=
    Sum.elim (fun a γ => l γ (single a.1 a.2 1)) fun a γ => q γ (single a.1.1 a.1.2 1) (single a.2.1 a.2.2 1)
  let tt : (Fin r × Fin r) ⊕ (aux_sym_6975 g × Fin r) × (aux_sym_6975 g × Fin r) → Γ → ℚ :=
    Sum.elim (fun a γ => c γ a.1 a.2) fun a γ => b γ a.1.1 a.1.2 * b γ a.2.1 a.2.2
  have e : ∀ γ δ, ∑ a, mm a δ * tt a γ = l δ (c γ) + q δ (b γ) (b γ) := fun γ δ => by
    rw [Fintype.sum_sum_type, sum_eq_lem_953 (l δ), sum_eq_lem_953 (q δ), LinearMap.sum_apply,
      Fintype.sum_prod_type (α₁ := aux_sym_6975 g × Fin r)]
    refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => mul_comm _ _) (Finset.sum_congr rfl fun a _ => ?_)
    rw [LinearMap.smul_apply, sum_eq_lem_953 (q δ _), Finset.smul_sum]
    exact Finset.sum_congr rfl fun a' _ => by simp only [mm, tt, Sum.elim_inr, smul_eq_mul]; ring
  have k : ∀ δ, (∀ S ∈ L, l δ S = 0) ∧ ∀ x ∈ B, q δ x x = 0 := by
    intro δ
    obtain ⟨ν, h1, n, h2, h3⟩ := aux_lem_11638 g Γ π (aux_sym_10678 π b) _ mm tt
      (fun f hf _ ⟨ν, h1, n, h2, h3⟩ => ⟨fun γ => f γ • ν γ, fun x => aux_lem_11858 hf (h1 x), f * n, mul_mem hf h2,
        fun γ => by simp only [Pi.mul_apply, LinearMap.smul_apply, h3, smul_eq_mul, mul_add]⟩)
      (fun _ ⟨ν, h1, n, h2, h3⟩ δ => ⟨fun γ => ν (γ * δ), fun x => aux_mem_lem_1019 (h1 x) δ, _,
        aux_lem_10668 ((hy δ).aux_sym_425 (μ := fun γ => ν (γ * δ)) fun x => aux_mem_lem_1019 (h1 x) δ) (aux_mem_lem_1019 h2 δ), fun γ => by
          simp only [h3, A.aux_sym_7843.aux_sym_1517, map_add, add_assoc]⟩)
      (by
        rintro (a | a)
        · refine ⟨hl _, fun δ => ⟨fun γ => (2⁻¹ : ℚ) • entryLinearMap ℚ ℚ a.1 a.2 ∘ₗ
            (matrixLinearMapDef_5 ℚ).flip (aux_sym_2041 ℚ (π γ) * b δ), fun x => (hy δ).aux_sym_378 ((2⁻¹ : ℚ) • entryLinearMap ℚ ℚ a.1 a.2 ∘ₗ matrixLinearMapDef_5 ℚ x),
            _, aux_mem_lem_346 (c δ a.1 a.2), fun γ => ?_⟩⟩
          simp only [tt, Sum.elim_inl, A.aux_sym_7843.aux_sym_828, Matrix.add_apply, Matrix.smul_apply, LinearMap.smul_apply,
            LinearMap.comp_apply, LinearMap.flip_apply, aux_eq_lem_14275, entryLinearMap_apply]
          ring
        · refine ⟨hq _ _, fun δ => ⟨fun γ => (aux_sym_2041 ℚ (π γ) * b δ) a.2.1 a.2.2 • entryLinearMap ℚ ℚ a.1.1 a.1.2 +
            (aux_sym_2041 ℚ (π γ) * b δ) a.1.1 a.1.2 • entryLinearMap ℚ ℚ a.2.1 a.2.2,
            fun x => aux_lem_10668 (aux_lem_11858 (hy δ _ _) (aux_mem_lem_346 _)) (aux_lem_11858 (hy δ _ _) (aux_mem_lem_346 _)),
            _, aux_lem_11858 (hy δ a.1.1 a.1.2) (hy δ a.2.1 a.2.2), fun γ => ?_⟩⟩
          simp only [tt, Sum.elim_inr, A.aux_sym_7843.aux_sym_1517, Matrix.add_apply, LinearMap.smul_apply, LinearMap.add_apply,
            entryLinearMap_apply, smul_eq_mul]
          ring)
      ⟨-μ, fun x => neg_mem (hμ x), -m, neg_mem hm, fun γ => by
        simp only [e, Pi.neg_apply, LinearMap.neg_apply]; linarith [h γ]⟩ δ
    exact aux_lem_30394 A _ _ h1 h2 fun γ => by rw [← e, ← h3]
  have h1 : ∀ γ, μ γ (b γ) = -m γ := fun γ => by
    have := h γ
    rw [(k γ).1 _ (A.mem γ).2, (k γ).2 _ (A.mem γ).1] at this
    linarith
  have h2 := aux_sym_8164 A hμ (aux_sym_7896 (neg_mem hm) h1)
  exact fun γ => ⟨(k γ).1, fun x hx => ⟨(k γ).2 x hx, h2 γ x hx⟩, by
    rw [← neg_eq_zero, ← h1, h2 γ _ (A.mem γ).1]⟩

theorem aux_lem_27943 : auxDef_5993 := fun _ => aux_lem_11638
theorem aux_lem_12162 : aux_decl_756 := fun _ _ => aux_sym_377

end aux_sym_2832.aux_sym_5475.aux_sym_8961
