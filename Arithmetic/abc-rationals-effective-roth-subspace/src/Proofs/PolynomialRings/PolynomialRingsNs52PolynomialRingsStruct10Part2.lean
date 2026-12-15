import Proofs.PolynomialRings.PolynomialRingsNs52MatrixStruct22Part2
import Proofs.CombinatoricsGraph.PolynomialRingsNs54MvpolyPolySupp

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs1930.WittSubspaceNs138 PolynomialRingsNs1930.AbelianHeightsNs338
open Fintype (card)

namespace PolynomialRingsNs2024

variable {σ Φ ψ Ξ : Type} {s r r' : ℕ} {𝓛 : PolynomialRingsNs116 σ r}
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
  | none => exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_le_lem_90 1
  | some φ =>
    dsimp only [Option.elim]
    split_ifs
    exacts [MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _, MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_le_lem_90 1]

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

variable [Fintype σ] [DecidableEq σ] {δ g W D l' : ℕ} {x : σ ⊕ Fin r → ℚ}
  {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ} {q : Φ → ℚ} {S : Type} [CommRing S] {c : 𝓛.γ → S} {v : Φ → S}

theorem transfer (h : MatrixStruct22 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : IsMvpolyPolyEqZeroPred32 (polynomialRingsDef_462 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {b : ℕ} {P Q : MvPolynomial (PolynomialRingsStruct10 𝓛 s r' Ξ) ℤ} (hP : Bounded2 b P) (hQ : Bounded2 b Q)
    (hb : 2 * (b + 1) ≤ polynomialRingsDef_462 (card σ + r) g W D l')
    (h0 : aeval (mvpolyPolyCoeffDef 𝓛 𝓛.c (matrixDef_466 𝒩.ε x V A ν) (q ∘ nm)) P =
      aeval (mvpolyPolyCoeffDef 𝓛 𝓛.c (matrixDef_466 𝒩.ε x V A ν) (q ∘ nm)) Q) :
    aeval (mvpolyPolyCoeffDef 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) P =
      aeval (mvpolyPolyCoeffDef 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) Q := by
  have hB : Bounded2 (b + 1) (P - Q) := sub_eq_add_neg P Q ▸
      MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1126 hP (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_tot_deg_eq_lem_20 hQ)
  have hS := MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.combinatorics_graph_prop_of_mvpoly_poly_lem_82 hB (mvpolyPolyDef_1212 𝒩 nm) fun i => by
    rcases i with k | k | p
    exacts [MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _, abs_mem_lem_148 k,
        MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _]
  have := hI _ (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (by rw [mul_one]; omega) hS) (by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1388 h.named, h.names, map_sub, h0, sub_self])
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1388 h.named, map_sub] at this
  exact sub_eq_zero.mp this

def mvpolyPolyDef_1202 {κ : Type} (j : κ → σ ⊕ Fin r) : 𝓛.γ ⊕ κ → PolynomialRingsStruct10 𝓛 s r' Ξ :=
  Sum.map id fun l => .inl (.inl (j l))

omit [Fintype σ] [DecidableEq σ] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_244 {κ T : Type} [CommRing T] (j : κ → σ ⊕ Fin r) (d : 𝓛.γ → T)
    (w : WittSubspaceNs788 (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T) (P : MvPolynomial (𝓛.γ ⊕ κ) ℤ) :
    aeval (mvpolyPolyCoeffDef 𝓛 d w t) (rename (mvpolyPolyDef_1202 j) P) = mvpolyPolyDef_56 d (w.x ∘ j) P := by
  rw [aeval_rename, aeval_def, algebraMap_int_eq]
  exact congrArg (fun f => eval₂ (Int.castRingHom T) f P)
      (funext fun i => by rcases i with k | l <;> rfl)

theorem det_sum_exists_lem (h : MatrixStruct22 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : IsMvpolyPolyEqZeroPred32 (polynomialRingsDef_462 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (a b : Fin s) :
    (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝒩.ε b)) * (𝒩.name.map fun o => o.elim 0 v).V
      (.inl (𝒩.ε b)) a = if a = b then 1 else 0 := by
  have hC : Bounded2 2 (if a = b then 1 else 0 : MvPolynomial (PolynomialRingsStruct10 𝓛 s r' Ξ) ℤ) := by
    split_ifs
    exacts [by simpa using MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60 (σ := PolynomialRingsStruct10 𝓛 s r' Ξ)
                 (g := 2) (m := 1) (by norm_num),
                 MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_le_lem_90 2]
  have h1 := transfer h hI (P := X (.inr (.inl (.inl (.inl (𝒩.ε b))))) * X
      (.inr (.inl (.inr (.inl (.inl (𝒩.ε b), a))))))
    (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _)
        (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _)) hC (polynomial_rings_le_lem_624 g W D l' (Nat.zero_le _)).1 (by
      have := h.point.ne_zero (.inl (𝒩.ε b))
      split_ifs with hab
      · simp [mvpolyPolyCoeffDef, artinGaloisDef_450, matrixDef_466, h.point.dual, hab, this]
      · simp [mvpolyPolyCoeffDef, artinGaloisDef_450, matrixDef_466, h.point.dual, hab])
  split_ifs at h1 ⊢ <;> simpa [mvpolyPolyCoeffDef, artinGaloisDef_450] using h1

theorem tangent_2 (h : MatrixStruct22 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : IsMvpolyPolyEqZeroPred32 (polynomialRingsDef_462 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {κ : Type} [Fintype κ] (j : κ → σ ⊕ Fin r) (hκ : card κ ≤ card σ + r)
    (R : MvPolynomial (𝓛.γ ⊕ κ) ℤ)
    (hR : Bounded2 g R) (col : κ → ConvexMeasureStruct (σ ⊕ Fin r) s 𝓛.s r') (u : κ → ℚ)
    (hu : ∑ l, mvpolyPolyDef_56 𝓛.c (x ∘ j) (pderiv (.inr l) R) * u l = 0)
    (hcol : ∀ l, artinGaloisDef_450 (matrixDef_466 𝒩.ε x V A ν) (col l) = u l / x (j l)) :
    ∑ l, mvpolyPolyDef_56 c ((𝒩.name.map fun o => o.elim 0 v).x ∘ j) (pderiv (.inr l) R) *
      ((𝒩.name.map fun o => o.elim 0 v).x (j l) * artinGaloisDef_450 (𝒩.name.map fun o => o.elim 0 v)
          (col l)) = 0 := by
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : WittSubspaceNs788 (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T), aeval (mvpolyPolyCoeffDef 𝓛 d w t)
        (∑ l, rename (mvpolyPolyDef_1202 (s := s) (r' := r') (Ξ := Ξ) j) (pderiv (.inr l) R) *
            (X (.inr (.inl (.inl (j l)))) * X (.inr (.inl (col l))))) =
      ∑ l, mvpolyPolyDef_56 d (w.x ∘ j) (pderiv (.inr l) R) * (w.x (j l) * artinGaloisDef_450 w (col l)) := by
    intro T _ d w t
    simp only [map_sum, map_mul, aeval_X, polynomial_rings_eq_of_mvpoly_poly_lem_244]
    rfl
  have hB := MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.card_sum_mem_of_mvpoly_poly_lem_10 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
    MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020
        (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.deriv_prop_of_mvpoly_poly_lem_30 hR (.inr l))
        (mvpolyPolyDef_1202 (s := s) (r' := r') (Ξ := Ξ) j))
      (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 (.inr
          (.inl (.inl (j l))) : PolynomialRingsStruct10 𝓛 s r' Ξ))
          (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 (.inr (.inl (col l)) : PolynomialRingsStruct10 𝓛 s r' Ξ)))
  rw [Finset.card_univ] at hB
  have h1 := transfer h hI hB (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_le_lem_90 _) (polynomial_rings_le_lem_624 g W D l'
      hκ).2.1 (by
    rw [key, map_zero]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans hu
    have := h.point.ne_zero (j l)
    rw [hcol]
    change _ * (x (j l) * (u l / x (j l))) = _
    congr 1
    field_simp)
  rwa [key, map_zero] at h1

theorem submodule_abs_le_of_matrix_lem (h : MatrixStruct22 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : IsMvpolyPolyEqZeroPred32 (polynomialRingsDef_462 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (core_arithmetic_eq_lem_15176 : ∀ φ, IsUnit (v φ)) :
    IsUnit (Matrix.of fun i j => Sum.elim ((𝒩.name.map fun o => o.elim 0 v).A (.inl i))
      ((𝒩.name.map fun o => o.elim 0 v).ν (.inl i)) (𝒩.span j)).det := by
  obtain ⟨p, hp⟩ := h.span
  let M : Matrix σ σ (MvPolynomial (PolynomialRingsStruct10 𝓛 s r' Ξ) ℤ) := Matrix.of fun i j =>
    X (.inr (.inl ((𝒩.span j).elim (fun a => .inr (.inr (.inl (.inl i, a)))) fun b =>
        .inr (.inr (.inr (.inl i, b))))))
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : WittSubspaceNs788 (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T), aeval (mvpolyPolyCoeffDef 𝓛 d w t) M.det =
          (Matrix.of fun i j => Sum.elim (w.A (.inl i)) (w.ν (.inl i)) (𝒩.span j)).det := by
    intro T _ d w t
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
    cases 𝒩.span j <;> rfl
  have h1 := transfer h hI (P := X (.inr (.inr p))) (b := card σ * (1 + card σ) + 1)
    (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190
        (by omega) (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _))
        (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190
            (by omega) (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.det_card_prop_of_mvpoly_poly_lem_8 M fun _ _ =>
                MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _))
    (polynomial_rings_le_lem_624 g W D l' (Nat.le_add_right _ r)).2.2 (by rw [key, aeval_X]; exact hp)
  rw [key, aeval_X] at h1
  rw [← h1]
  exact core_arithmetic_eq_lem_15176 (nm p)

end PolynomialRingsNs2024

theorem polynomial_rings_eq_lem_3668 : PolynomialRingsNs2024 := by
  intro _ σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c v h hI core_arithmetic_eq_lem_15176
  refine ⟨fun a b => PolynomialRingsNs2024.det_sum_exists_lem h hI a b, fun a i => ?_, fun a i => ?_, fun a i => ?_,
    fun a i hi => ?_, PolynomialRingsNs2024.submodule_abs_le_of_matrix_lem h hI core_arithmetic_eq_lem_15176⟩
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

end ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
