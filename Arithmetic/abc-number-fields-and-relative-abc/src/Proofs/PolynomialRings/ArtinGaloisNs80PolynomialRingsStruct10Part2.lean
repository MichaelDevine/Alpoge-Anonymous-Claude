import Proofs.MatrixLinear.ArtinGaloisNs80MatrixLinearNs1008
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart7

noncomputable section
namespace Arithmetic2.RelativeForm.ArtinGaloisNs80
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.One Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518
open Fintype (card)
open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
variable {F : Type} [Field F]

namespace PolynomialRingsNs2024

variable {σ Φ ψ Ξ : Type} {s r r' : ℕ} {𝓛 : PolynomialRingsNs116 σ r} {c₀ : 𝓛.γ → F}
  {𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ} {nm : Ξ → Φ}

abbrev PolynomialRingsStruct10 (𝓛 : PolynomialRingsNs116 σ r) (s r' : ℕ) (Ξ : Type) : Type :=
  𝓛.γ ⊕ (ConvexMeasureStruct (σ ⊕ Fin r) s 𝓛.s r' ⊕ Ξ)

def mvpolyPolyCoeffDef (𝓛 : PolynomialRingsNs116 σ r) {S : Type} (d : 𝓛.γ → S) (w : WittSubspaceNs788 (σ ⊕ Fin r) s 𝓛.s r' S)
    (t : Ξ → S) :
    PolynomialRingsStruct10 𝓛 s r' Ξ → S :=
  Sum.elim d (Sum.elim (artinGaloisDef_450 w) t)

open Classical in
def mvpolyPolyDef_660 (𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) (k : ConvexMeasureStruct (σ ⊕ Fin r) s 𝓛.s r') :
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  (artinGaloisDef_450 𝒩.name k).elim 0 fun φ => if h : φ ∈ Set.range nm then X (.inr h.choose) else 0

def mvpolyPolyDef_1212 (𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) : PolynomialRingsStruct10 𝓛 s r' Ξ →
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  Sum.elim (X ∘ .inl) (Sum.elim (mvpolyPolyDef_660 𝒩 nm) (X ∘ .inr))

theorem polynomial_rings_eq_lem_1812 {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : WittSubspaceNs788 ι s s' r' S)
    (k : ConvexMeasureStruct ι s s' r') :
    artinGaloisDef_450 (z.map f) k = f (artinGaloisDef_450 z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

theorem abs_mem_lem_148 (k : ConvexMeasureStruct (σ ⊕ Fin r) s 𝓛.s r') :
    Bounded2 1 (mvpolyPolyDef_660 𝒩 nm k) := by
  unfold mvpolyPolyDef_660
  cases artinGaloisDef_450 𝒩.name k with
  | none => exact mvpoly_poly_le_lem_90 1
  | some φ =>
    dsimp only [Option.elim]
    split_ifs
    exacts [mvpoly_poly_inj_le_lem_8 _, mvpoly_poly_le_lem_90 1]

theorem polynomial_rings_eq_lem_2936 (hn : ∀ k φ, artinGaloisDef_450 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type}
    [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (k : ConvexMeasureStruct (σ ⊕ Fin r) s 𝓛.s r') :
    aeval (Sum.elim d (w ∘ nm)) (mvpolyPolyDef_660 𝒩 nm k) =
        artinGaloisDef_450 (𝒩.name.map fun o => o.elim 0 w) k := by
  rw [polynomial_rings_eq_lem_1812]
  unfold mvpolyPolyDef_660
  cases hk : artinGaloisDef_450 𝒩.name k with
  | none => simp
  | some φ =>
    have hφ := hn k φ hk
    simp only [Option.elim, hφ, ↓reduceDIte, aeval_X, Sum.elim_inr, Function.comp_apply,
        hφ.choose_spec]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1388 (hn : ∀ k φ, artinGaloisDef_450 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type}
    [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (H : MvPolynomial (PolynomialRingsStruct10 𝓛 s r' Ξ) ℤ) :
    aeval (Sum.elim d (w ∘ nm)) (aeval (mvpolyPolyDef_1212 𝒩 nm) H) =
      aeval (mvpolyPolyCoeffDef 𝓛 d (𝒩.name.map fun o => o.elim 0 w) (w ∘ nm)) H := by
  rw [aeval_eq_bind₁, aeval_bind₁]
  refine congrArg (fun f => aeval f H) (funext fun i => ?_)
  rcases i with k | k | p
  · simp [mvpolyPolyDef_1212, mvpolyPolyCoeffDef]
  · simp [mvpolyPolyDef_1212, mvpolyPolyCoeffDef, polynomial_rings_eq_lem_2936 hn]
  · simp [mvpolyPolyDef_1212, mvpolyPolyCoeffDef]

theorem polynomial_rings_le_lem_624 (g W D l' : ℕ) {N n : ℕ} (hn : n ≤ N) :
    2 * (2 + 1) ≤ polynomialRingsDef_462 N g W D l' ∧ 2 * (2 * g + (1 + 1) + n + 1) ≤ polynomialRingsDef_462 N g W D l' ∧
      2 * (n * (1 + n) + 1 + 1) ≤ polynomialRingsDef_462 N g W D l' := by
  unfold polynomialRingsDef_462 polynomialRingsDef_74
  have h1 : n * (1 + n) ≤ N * N + N := by nlinarith
  have h2 : 2 * g + N + 2 ≤ (N + 1) * (2 * g + N + 2) := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> omega

variable [Fintype σ] [DecidableEq σ] {δ g W D l' : ℕ} {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) F} {q : Φ → F} {S : Type} [CommRing S] {c : 𝓛.γ → S} {v : Φ → S}

theorem transfer (h : MatrixStruct22 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : IsMvpolyPolyEqZeroPred32 (polynomialRingsDef_462 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {b : ℕ} {P Q : MvPolynomial (PolynomialRingsStruct10 𝓛 s r' Ξ) ℤ} (hP : Bounded2 b P) (hQ : Bounded2 b Q)
    (hb : 2 * (b + 1) ≤ polynomialRingsDef_462 (card σ + r) g W D l')
    (h0 : aeval (mvpolyPolyCoeffDef 𝓛 c₀ (matrixDef_466 𝒩.ε x V A ν) (q ∘ nm)) P =
      aeval (mvpolyPolyCoeffDef 𝓛 c₀ (matrixDef_466 𝒩.ε x V A ν) (q ∘ nm)) Q) :
    aeval (mvpolyPolyCoeffDef 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) P =
      aeval (mvpolyPolyCoeffDef 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) Q := by
  have hB : Bounded2 (b + 1) (P - Q) := sub_eq_add_neg P Q ▸ polynomial_rings_prop_of_mvpoly_poly_lem_1126 hP (mvpoly_poly_tot_deg_eq_lem_20 hQ)
  have hS := combinatorics_graph_prop_of_mvpoly_poly_lem_82 hB (mvpolyPolyDef_1212 𝒩 nm) fun i => by
    rcases i with k | k | p
    exacts [mvpoly_poly_inj_le_lem_8 _, abs_mem_lem_148 k, mvpoly_poly_inj_le_lem_8 _]
  have := hI _ (witt_subspace_prop_of_mvpoly_poly_lem_190 (by rw [mul_one]; omega) hS) (by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1388 h.named, h.names, map_sub, h0, sub_self])
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1388 h.named, map_sub] at this
  exact sub_eq_zero.mp this

def mvpolyPolyDef_1202 {κ : Type} (j : κ → σ ⊕ Fin r) : 𝓛.γ ⊕ κ → PolynomialRingsStruct10 𝓛 s r' Ξ :=
  Sum.map id fun l => .inl (.inl (j l))

omit [Fintype σ] [DecidableEq σ] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_244 {κ T : Type} [CommRing T] (j : κ → σ ⊕ Fin r) (d : 𝓛.γ → T)
    (w : WittSubspaceNs788 (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T) (P : MvPolynomial (𝓛.γ ⊕ κ) ℤ) :
    aeval (mvpolyPolyCoeffDef 𝓛 d w t) (rename (mvpolyPolyDef_1202 j) P) = abelianHeightsDef_36 d (w.x ∘ j) P := by
  rw [aeval_rename, aeval_def, algebraMap_int_eq]
  exact congrArg (fun f => eval₂ (Int.castRingHom T) f P)
      (funext fun i => by rcases i with k | l <;> rfl)

theorem det_sum_exists_lem (h : MatrixStruct22 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : IsMvpolyPolyEqZeroPred32 (polynomialRingsDef_462 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (a b : Fin s) :
    (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝒩.ε b)) * (𝒩.name.map fun o => o.elim 0 v).V
        (.inl (𝒩.ε b)) a =
      if a = b then 1 else 0 := by
  have hC : Bounded2 2 (if a = b then 1 else 0 : MvPolynomial (PolynomialRingsStruct10 𝓛 s r' Ξ) ℤ) := by
    split_ifs
    exacts [by simpa using mvpoly_poly_tot_deg_le_lem_60 (σ := PolynomialRingsStruct10 𝓛 s r' Ξ) (g := 2) (m := 1) (by norm_num),
                 mvpoly_poly_le_lem_90 2]
  have h1 := transfer h hI (P := X (.inr (.inl (.inl (.inl (𝒩.ε b))))) * X
      (.inr (.inl (.inr (.inl (.inl (𝒩.ε b), a))))))
    (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 _) (mvpoly_poly_inj_le_lem_8 _)) hC (polynomial_rings_le_lem_624 g W D l' (Nat.zero_le _)).1 (by
      have := h.point.ne_zero (.inl (𝒩.ε b))
      split_ifs with hab
      · simp [mvpolyPolyCoeffDef, artinGaloisDef_450, matrixDef_466, h.point.dual, hab, this]
      · simp [mvpolyPolyCoeffDef, artinGaloisDef_450, matrixDef_466, h.point.dual, hab])
  split_ifs at h1 ⊢ <;> simpa [mvpolyPolyCoeffDef, artinGaloisDef_450] using h1

theorem tangent_2 (h : MatrixStruct22 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : IsMvpolyPolyEqZeroPred32 (polynomialRingsDef_462 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {κ : Type} [Fintype κ] (j : κ → σ ⊕ Fin r) (hκ : card κ ≤ card σ + r)
    (R : MvPolynomial (𝓛.γ ⊕ κ) ℤ)
    (hR : Bounded2 g R) (col : κ → ConvexMeasureStruct (σ ⊕ Fin r) s 𝓛.s r') (u : κ → F)
    (hu : ∑ l, abelianHeightsDef_36 c₀ (x ∘ j) (pderiv (.inr l) R) * u l = 0)
    (hcol : ∀ l, artinGaloisDef_450 (matrixDef_466 𝒩.ε x V A ν) (col l) = u l / x (j l)) :
    ∑ l, abelianHeightsDef_36 c ((𝒩.name.map fun o => o.elim 0 v).x ∘ j) (pderiv (.inr l) R) *
      ((𝒩.name.map fun o => o.elim 0 v).x (j l) * artinGaloisDef_450 (𝒩.name.map fun o => o.elim 0 v)
          (col l)) = 0 := by
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : WittSubspaceNs788 (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T),
      aeval (mvpolyPolyCoeffDef 𝓛 d w t) (∑ l, rename (mvpolyPolyDef_1202 (s := s) (r' := r') (Ξ := Ξ) j)
          (pderiv (.inr l) R) *
        (X (.inr (.inl (.inl (j l)))) * X (.inr (.inl (col l))))) =
      ∑ l, abelianHeightsDef_36 d (w.x ∘ j) (pderiv (.inr l) R) * (w.x (j l) * artinGaloisDef_450 w (col l)) := by
    intro T _ d w t
    simp only [map_sum, map_mul, aeval_X, polynomial_rings_eq_of_mvpoly_poly_lem_244]
    rfl
  have hB := card_sum_mem_of_mvpoly_poly_lem_10 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
    polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (deriv_prop_of_mvpoly_poly_lem_30 hR (.inr l))
        (mvpolyPolyDef_1202 (s := s) (r' := r') (Ξ := Ξ) j))
      (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 (.inr (.inl (.inl (j l))) : PolynomialRingsStruct10 𝓛 s r' Ξ))
          (mvpoly_poly_inj_le_lem_8 (.inr (.inl (col l)) : PolynomialRingsStruct10 𝓛 s r' Ξ)))
  rw [Finset.card_univ] at hB
  have h1 := transfer h hI hB (mvpoly_poly_le_lem_90 _) (polynomial_rings_le_lem_624 g W D l' hκ).2.1 (by
    rw [key, map_zero]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans hu
    have := h.point.ne_zero (j l)
    rw [hcol]
    change _ * (x (j l) * (u l / x (j l))) = _
    congr 1
    field_simp)
  rwa [key, map_zero] at h1

theorem submodule_abs_le_of_matrix_lem (h : MatrixStruct22 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : IsMvpolyPolyEqZeroPred32 (polynomialRingsDef_462 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (core_arithmetic_eq_lem_15176 : ∀ φ, IsUnit (v φ)) :
    IsUnit (Matrix.of fun i j => Sum.elim ((𝒩.name.map fun o => o.elim 0 v).A (.inl i))
      ((𝒩.name.map fun o => o.elim 0 v).ν (.inl i)) (𝒩.span j)).det := by
  obtain ⟨p, hp⟩ := h.span
  let M : Matrix σ σ (MvPolynomial (PolynomialRingsStruct10 𝓛 s r' Ξ) ℤ) := Matrix.of fun i j =>
    X (.inr (.inl ((𝒩.span j).elim (fun a => .inr (.inr (.inl (.inl i, a)))) fun b =>
        .inr (.inr (.inr (.inl i, b))))))
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : WittSubspaceNs788 (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T),
      aeval (mvpolyPolyCoeffDef 𝓛 d w t) M.det = (Matrix.of fun i j =>
          Sum.elim (w.A (.inl i)) (w.ν (.inl i)) (𝒩.span j)).det := by
    intro T _ d w t
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
    cases 𝒩.span j <;> rfl
  have h1 := transfer h hI (P := X (.inr (.inr p))) (b := card σ * (1 + card σ) + 1)
    (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (mvpoly_poly_inj_le_lem_8 _))
        (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (det_card_prop_of_mvpoly_poly_lem_8 M fun _ _ => mvpoly_poly_inj_le_lem_8 _))
    (polynomial_rings_le_lem_624 g W D l' (Nat.le_add_right _ r)).2.2 (by rw [key, aeval_X]; exact hp)
  rw [key, aeval_X] at h1
  rw [← h1]
  exact core_arithmetic_eq_lem_15176 (nm p)

end PolynomialRingsNs2024

theorem polynomial_rings_eq_lem_3668 : PolynomialRingsNs2024 := by
  intro _ σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c v h hI core_arithmetic_eq_lem_15176
  refine ⟨fun a b => PolynomialRingsNs2024.det_sum_exists_lem h hI a b, fun a i => ?_, fun a i => ?_, fun a i => ?_,
      fun a i hi => ?_,
    PolynomialRingsNs2024.submodule_abs_le_of_matrix_lem h hI core_arithmetic_eq_lem_15176⟩
  · exact PolynomialRingsNs2024.tangent_2 h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inl (l, a)))
        (V (𝒩.ε a))
      (h.point.tangent _ i) fun _ => rfl
  · exact PolynomialRingsNs2024.tangent_2 h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inl (l, a)))) (A a)
      ((h.point.prop_fld_1704 a).1 i) fun _ => rfl
  · exact PolynomialRingsNs2024.tangent_2 h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inr (l, a)))) (ν a)
      (h.normal a i) fun _ => rfl
  · exact PolynomialRingsNs2024.tangent_2 h hI Sum.inl (Nat.le_add_right _ r) (𝓛.R i) (h.size.2.1 i)
      (fun l => .inr (.inr (.inl (.inl l, a)))) (fun l => A a (.inl l))
          ((h.point.prop_fld_1704 a).2 i hi) fun _ => rfl

end Arithmetic2.RelativeForm.ArtinGaloisNs80

end

noncomputable section
namespace Arithmetic2.RelativeForm.ArtinGaloisNs80
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
variable {F : Type} [Field F]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1018 {σ τ : Type} {f : σ → τ}
    (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (h : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1012 {σ γ γ' : Type} {r : ℕ} (c : γ → F) (c' : γ' → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    subst (Sum.elim c c') (rename (Sum.map Sum.inl (Sum.inl : σ → σ ⊕ Fin r)) P) =
      rename Sum.inl (subst c P) := by
  simp only [subst, aeval_rename]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rcases i with k | l <;> simp [hp]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1174 {ι γ γ' : Type} (c : γ → F) (c' : γ' → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst (Sum.elim c c') (rename (Sum.map Sum.inl id) P) = subst c P := by
  have h : (Sum.elim (fun k => C (Sum.elim c c' k)) X ∘ Sum.map Sum.inl id : γ ⊕ ι →
      MvPolynomial ι F) =
      Sum.elim (fun k => C (c k)) X := by
    funext i
    rcases i with k | l <;> rfl
  simp only [subst, aeval_rename, h]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_232 {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c P) = abelianHeightsDef_36 c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* F) = abelianHeightsDef_36 c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [abelianHeightsDef_36]
    · rintro (k | l) <;> simp [abelianHeightsDef_36]
  exact RingHom.congr_fun h P

private theorem deriv_eq_zero_of_mvpoly_poly_lem_2 {σ ν : Type} (Q : MvPolynomial σ F) (j : ν) :
    pderiv (Sum.inr j : σ ⊕ ν) (rename Sum.inl Q) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (vars_rename _ _ h)
  exact Sum.inl_ne_inr hk

theorem polynomial_rings_eq_lem_2882 : PolynomialRingsStruct242 := by
  intro σ γ' _ _ r g 𝓛 F _ c₀
    c' x V A hS hA
  classical
  have hF : ∀ l, subst (Sum.elim c₀ c') (IsMvpolyPolyPropPred144 𝓛 γ' (.inl l)) =
      rename Sum.inl (subst c₀ (𝓛.R l)) :=
    fun l => polynomial_rings_eq_of_mvpoly_poly_lem_1012 c₀ c' (𝓛.R l)
  have hG : ∀ i, subst (Sum.elim c₀ c') (IsMvpolyPolyPropPred144 𝓛 γ' (.inr i)) = subst c₀ (𝓛.ρ i) :=
    fun i => polynomial_rings_eq_of_mvpoly_poly_lem_1174 c₀ c' (𝓛.ρ i)
  have hT : ∀ l, Sum.inl l ∈ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) ↔
      l ∈ Finset.univ.map 𝓛.e := by
    intro l; simp [Finset.mem_map]
  have hT' : ∀ i, Sum.inr i ∉ Finset.univ.map
      (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) := by
    intro i; simp [Finset.mem_map]
  refine ⟨?_, ?_, ?_⟩
  · rintro (l | i)
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_1018 (Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩)
          (hS.2.1 l)
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_1018 (Sum.map_injective.2
          ⟨Sum.inl_injective, Function.injective_id⟩)
        (hS.2.2 i)
  · rintro (l | i) hi <;> dsimp only
    · rw [hF, aeval_rename]
      exact hA.etale.1 l fun h => hi ((hT l).2 h)
    · rw [hG, polynomial_rings_eq_of_mvpoly_poly_lem_232]
      exact hA.zero i
  · intro v core_arithmetic_eq_lem_15176 hsum
    have h1 : v ∘ Sum.inl = 0 := by
      apply hA.etale.2
      · intro l hl
        exact core_arithmetic_eq_lem_15176 _ ((hT l).2 hl)
      · intro l hl
        dsimp only
        have := hsum (.inl l) fun h => hl ((hT l).1 h)
        dsimp only at this
        rw [hF, Fintype.sum_sum_type] at this
        simpa [pderiv_rename Sum.inl_injective, aeval_rename, deriv_eq_zero_of_mvpoly_poly_lem_2] using this
    have h2 : v ∘ Sum.inr = 0 := by
      have diff_det_eq_of_matrix_lem_6 := hA.prop_fld_1786
      rw [matrixDetDerivDef, AlgHom.map_det] at diff_det_eq_of_matrix_lem_6
      by_contra coeff_ne_zero_of_val_lem
      refine diff_det_eq_of_matrix_lem_6 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, coeff_ne_zero_of_val_lem, ?_⟩)
      funext i
      have := hsum (.inr i) (hT' i)
      dsimp only at this
      rw [hG, Fintype.sum_sum_type] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm, show ∀ l, v (.inl l) = 0 from congrFun h1]
          using this
    funext l
    rcases l with l | j
    · exact congrFun h1 l
    · exact congrFun h2 j

end Arithmetic2.RelativeForm.ArtinGaloisNs80

end

noncomputable section
namespace Arithmetic2.RelativeForm.ArtinGaloisNs80
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.One
open Fintype (card)
open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
variable {F : Type} [Field F]

namespace PolynomialRingsNs2208

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_400 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : abelianHeightsDef_36 c x P = aeval (Sum.elim c x) P := by
  rw [aeval_def]
  rfl

private def IsMvpolyPolyEqPred34 {κ γ' ι Ψ : Type} : κ ⊕ (ι ⊕ Ψ) → ((κ ⊕ γ') ⊕ ι) ⊕ Ψ :=
  Sum.elim (fun k => .inl (.inl (.inl k))) (Sum.elim (fun l => .inl (.inr l)) .inr)

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_96 (hB : CombinatoricsGraphNs518) (hIQ : PolynomialRingsNs1898) {κ γ' ι Ψ Φ S : Type}
    [Fintype Ψ]
    [CommRing S] (m e : ℕ) (artinGaloisDef_1328 : κ → F) (c' : γ' → F) (x : ι → F) (cS : κ ⊕ γ' → S) (q : Φ → F)
        (v : Φ → S)
    (co : ι → Φ) (sym : Ψ → Φ) (num den : Ψ → MvPolynomial ((κ ⊕ γ') ⊕ ι) ℤ) (h_step_hyp_13532 : q ∘ co = x)
    (hsym : ∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f) ∧ abelianHeightsDef_36 (Sum.elim artinGaloisDef_1328 c') x (den f) ≠ 0 ∧
      abelianHeightsDef_36 (Sum.elim artinGaloisDef_1328 c') x (den f) * q (sym f) = abelianHeightsDef_36 (Sum.elim artinGaloisDef_1328 c') x (num f))
    (hunit : ∀ f, IsUnit (abelianHeightsDef_36 cS (v ∘ co) (den f)) ∧
      v (sym f) * abelianHeightsDef_36 cS (v ∘ co) (den f) = abelianHeightsDef_36 cS (v ∘ co) (num f))
    (h_step_hyp_38046 : ∀ h, Bounded2 (2 * (m + 1) * (card Ψ * e + 1)) h → abelianHeightsDef_36 (Sum.elim artinGaloisDef_1328 c') x h = 0 →
      abelianHeightsDef_36 cS (v ∘ co) h = 0) :
    IsMvpolyPolyEqZeroPred32 m (Sum.elim artinGaloisDef_1328 (q ∘ Sum.elim co sym))
        (Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym)) := by
  have key := hIQ hB m e ((κ ⊕ γ') ⊕ ι) Ψ F S (Sum.elim (Sum.elim artinGaloisDef_1328 c') x)
      (Sum.elim cS (v ∘ co)) num den
    (q ∘ sym) (v ∘ sym) (fun f => ⟨(hsym f).1, (hsym f).2.1⟩)
    (fun f => by
      rw [← polynomial_rings_eq_of_mvpoly_poly_lem_400, ← polynomial_rings_eq_of_mvpoly_poly_lem_400]
      exact ⟨(hsym f).2.2.1, (hsym f).2.2.2⟩)
    (fun f => by
      rw [← polynomial_rings_eq_of_mvpoly_poly_lem_400, ← polynomial_rings_eq_of_mvpoly_poly_lem_400, mul_comm]
      exact hunit f)
    (fun h hb h0 => by
      rw [← polynomial_rings_eq_of_mvpoly_poly_lem_400] at h0 ⊢
      exact h_step_hyp_38046 h hb h0)
  have hy : Sum.elim (Sum.elim (Sum.elim artinGaloisDef_1328 c') x) (q ∘ sym) ∘ IsMvpolyPolyEqPred34 =
      Sum.elim artinGaloisDef_1328 (q ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f
    · rfl
    · exact (congrFun h_step_hyp_13532 l).symm
    · rfl
  have hw : Sum.elim (Sum.elim cS (v ∘ co)) (v ∘ sym) ∘ IsMvpolyPolyEqPred34 =
      Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f <;> rfl
  intro h hb h0
  have hb' : Bounded2 m (rename (IsMvpolyPolyEqPred34 (γ' := γ')) h) :=
    (hB (κ ⊕ (ι ⊕ Ψ)) (((κ ⊕ γ') ⊕ ι) ⊕ Ψ) m m h 0).2.2.2.2.2.2.2.2.2.1 hb _
  have := key _ hb' (by rw [aeval_rename, hy]; exact h0)
  rwa [aeval_rename, hw] at this

private theorem polynomial_rings_prop_of_matrix_lem_6 (hB : CombinatoricsGraphNs518) {σ Φ ψ Ψ S : Type} [Fintype σ] [DecidableEq σ]
    [CommRing S]
    {s r r' δ g W D l' : ℕ} {𝓛 : PolynomialRingsNs116 σ r} {c₀ : 𝓛.γ → F} {𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ}
    {x : σ ⊕ Fin r → F}
    {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
    {ν : Matrix (Fin r') (σ ⊕ Fin r) F}
    {q : Φ → F} {co : σ ⊕ Fin r → Φ} {sym : Ψ → Φ} {c : 𝓛.γ → S} {v : Φ → S}
    (h_eq_hyp_5914 : MatrixStruct22 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym)) (h_step_hyp_13532 : q ∘ co = x)
    (h_step_hyp_38046 : IsMvpolyPolyEqZeroPred32 (polynomialRingsDef_462 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ Sum.elim co sym))
      (Sum.elim c (v ∘ Sum.elim co sym))) (l : σ ⊕ Fin r) : (𝒩.name.x l).elim 0 v = v (co l) := by
  let m := polynomialRingsDef_462 (card σ + r) g W D l'
  have hF : 2 ≤ m := by simp only [m, polynomialRingsDef_462]; omega
  have mono : ∀ (P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ) (a b : ℕ), a ≤ b → Bounded2 a P →
      Bounded2 b P :=
    fun P a b => (hB _ Empty a b P 0).1
  have hX : ∀ i : 𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ), Bounded2 1 (X i : MvPolynomial _ ℤ) :=
      (hB _ Empty 0 0 0 0).2.2.1
  have hx : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg WittSubspaceNs788.x h_eq_hyp_5914.names) l
  have h_step_hyp_20832 : q (co l) = x l := congrFun h_step_hyp_13532 l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hx
    have h0 : aeval (Sum.elim c₀ (q ∘ Sum.elim co sym))
        (X (.inr (.inl l)) : MvPolynomial (𝓛.γ ⊕ _) ℤ) = 0 := by
      rw [aeval_X]
      exact h_step_hyp_20832.trans hx.symm
    have := h_step_hyp_38046 _ (mono _ 1 m (by omega) (hX _)) h0
    rw [aeval_X] at this
    exact this.symm
  | some φ =>
    rw [hn] at hx
    obtain ⟨p, hp⟩ := h_eq_hyp_5914.named (.inl l) φ hn
    subst hp
    let P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p) - X (.inr (.inl l))
    have hb : Bounded2 m P := by
      let Y : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr (.inl l))
      let Z : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p)
      have hneg : Bounded2 1 (-Y) := (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Y 0).2.2.2.2.1 (hX _)
      have matrix_linear_le_lem_250 : Bounded2 2 (Z + -Y) :=
        (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Z (-Y)).2.2.2.2.2.1 (hX _) hneg
      have hP : P = Z + -Y := sub_eq_add_neg _ _
      rw [hP]
      exact mono _ 2 m hF matrix_linear_le_lem_250
    have h0 : aeval (Sum.elim c₀ (q ∘ Sum.elim co sym)) P = 0 := by
      simp only [P, map_sub, aeval_X]
      exact sub_eq_zero.mpr (hx.trans h_step_hyp_20832.symm)
    have := h_step_hyp_38046 P hb h0
    simp only [P, map_sub, aeval_X] at this
    exact sub_eq_zero.mp this

end PolynomialRingsNs2208

open PolynomialRingsNs2208 in
theorem polynomial_rings_eq_lem_1152 : PolynomialRingsNs2208 := by
  intro hB hIQ hE hC h_card_hyp_78 hN σ γ' γ Φ ψ Ψ _ _ _ s r r' δ g e W D l' 𝓛 F _ c₀
    𝒩 𝓜 I c' matrix_linear_ne_zero_lem_760 x V A ν q num den co sym hM
    h_step_hyp_13532 h_eq_hyp_5914 hsym S _ c T Θ v hI hP hT hunit h_step_hyp_38046
  have h_eq_hyp_1602 := polynomial_rings_prop_of_mvpoly_poly_lem_96 hB hIQ (polynomialRingsDef_462 (card σ + r) g W D l') e c₀ c' x
      (c ∘ matrix_linear_ne_zero_lem_760) q v co sym num den
    h_step_hyp_13532 hsym hunit h_step_hyp_38046
  have hu : ∀ φ, IsUnit (v φ) := fun φ =>
    IsUnit.of_mul_eq_one _ ((hM S c T Θ v hI hP.1 hP.2.1 hP.2.2).2.1 φ)
  have hT' : ∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i := fun i =>
    (polynomial_rings_prop_of_matrix_lem_6 hB h_eq_hyp_5914 h_step_hyp_13532 h_eq_hyp_1602 (.inl (𝓛.e i))).trans (hT i)
  exact ⟨hE hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ matrix_linear_ne_zero_lem_760 ∘ Sum.inl) T v h_eq_hyp_5914 h_eq_hyp_1602 hu hT',
    hC hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ matrix_linear_ne_zero_lem_760 ∘ Sum.inl) v h_eq_hyp_5914 h_eq_hyp_1602 hu,
    h_card_hyp_78 hB hN σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ matrix_linear_ne_zero_lem_760 ∘ Sum.inl) v h_eq_hyp_5914 h_eq_hyp_1602 hu⟩

end Arithmetic2.RelativeForm.ArtinGaloisNs80

end
