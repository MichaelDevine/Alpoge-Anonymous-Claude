module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTellTensorLiouville14

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureGlueNs
variable {A B : Type}

structure CoreArithmeticNs3032 (e : TensorLiouvilleTellNs A) (φ : A → ∀ l, e.X l) : Prop where
  one : ∀ ω, e.T ω (φ ω) = 1
  zero : ∀ ω z, z ≠ φ ω → e.T ω z = 0
  wt : ∀ l x, e.wt l x = 0

namespace CoreArithmeticNs3032
variable {e e' : TensorLiouvilleTellNs A} {f : TensorLiouvilleTellNs B} {φ : A → ∀ l, e.X l} {φ' : A → ∀ l, e'.X l} {ψ : B → ∀ l, f.X l}

theorem witt_subspace_eq_lem_40 (h : CoreArithmeticNs3032 e φ) (x) : e.witt_subspace_eq_lem_40 x = e.polynomial_rings_lt_lem_158 := by simp [TensorLiouvilleTellNs.witt_subspace_eq_lem_40, h.wt]

theorem core_arithmetic_exists_lem_304 (h : CoreArithmeticNs3032 e φ) {ω x} (hx : e.T ω x ≠ 0) : x = φ ω := by
  by_contra hn
  exact hx (h.zero ω x hn)

theorem IsAbsExistsPred156 (h : CoreArithmeticNs3032 e φ) (h' : CoreArithmeticNs3032 e' φ') (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (hw : e.polynomial_rings_lt_lem_158 ≤ e'.polynomial_rings_lt_lem_158)
    (hφ : ∀ l ω ω', (∀ l', e'.d l' = e.d l → φ' ω l' = φ' ω' l') → φ ω l = φ ω' l) : e.TensorLiouvilleNs146 e' := by
  classical
  let P : Finset EuclideanPlaneR2 := univ.image e.d ∪ univ.image e'.d
  let S : CoreArithmeticStruct8 ℚ e.X e'.X e.d e'.d :=
    { Z := P
      place := Subtype.val
      p l := ⟨e.d l, mem_union_left _ (mem_image_of_mem _ (mem_univ l))⟩
      p' l := ⟨e'.d l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
      hp _ := rfl
      hp' _ := rfl
      A z x x' := if ∃ ω, (∀ l, e.d l = z → x l = φ ω l) ∧ ∀ l, e'.d l = z → x' l = φ' ω l then 1 else 0
      loc z x₁ x₂ x₁' x₂' h₁ h₂ := by
        refine if_congr (exists_congr fun ω => and_congr ?_ ?_) rfl rfl
        · exact forall_congr' fun l => imp_congr_right fun hl => by rw [h₁ l (Subtype.ext hl)]
        · exact forall_congr' fun l => imp_congr_right fun hl => by rw [h₂ l (Subtype.ext hl)] }
  refine Relation.ReflTransGen.single ⟨hd, S, fun ω x => ?_, fun _ _ _ _ _ => by rwa [h.witt_subspace_eq_lem_40, h'.witt_subspace_eq_lem_40]⟩
  rw [Finset.sum_eq_single (φ' ω) (fun x' _ hx' => by rw [h'.zero ω x' hx', mul_zero]) (by simp), h'.one, mul_one]
  by_cases hx : x = φ ω
  · rw [hx, h.one]
    exact (Finset.prod_eq_one fun z _ => ite_eq_left ⟨ω, fun _ _ => rfl, fun _ _ => rfl⟩).symm
  · rw [h.zero ω x hx]
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
    refine (Finset.prod_eq_zero (mem_univ (S.p l)) (ite_eq_right ?_)).symm
    rintro ⟨ω', h₁, h₂⟩
    exact hl ((h₁ l rfl).trans (hφ l ω ω' h₂).symm)

theorem tensorLiouvilleDef_10 (h : CoreArithmeticNs3032 e φ) (g : B → A) : CoreArithmeticNs3032 (e.tensorLiouvilleDef_10 g) fun b => φ (g b) :=
  ⟨fun _ => h.one _, fun _ => h.zero _, h.wt⟩

theorem mul (h : CoreArithmeticNs3032 e φ) (h' : CoreArithmeticNs3032 f ψ) :
    CoreArithmeticNs3032 (e.mul f) fun ω => Sum.rec (φ ω.1) (ψ ω.2) where
  one ω := by
    change e.T ω.1 (φ ω.1) * f.T ω.2 (ψ ω.2) = 1
    rw [h.one, h'.one, mul_one]
  zero ω z hz := by
    change e.T ω.1 (fun l => z (.inl l)) * f.T ω.2 (fun l => z (.inr l)) = 0
    by_contra hn
    refine hz (funext fun l => ?_)
    rcases l with l | l
    · exact congrFun (h.core_arithmetic_exists_lem_304 (left_ne_zero_of_mul hn)) l
    · exact congrFun (h'.core_arithmetic_exists_lem_304 (right_ne_zero_of_mul hn)) l
  wt l x := by
    rcases l with l | l
    exacts [h.wt l x, h'.wt l x]

theorem tensorLiouvilleDef_14 [Fintype A] (h : CoreArithmeticNs3032 e φ) {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)]
    (convexMeasureDef_462 : ∀ p, A → M p) (q : Q → EuclideanPlaneR2) : CoreArithmeticNs3032 (e.tensorLiouvilleDef_14 M convexMeasureDef_462 q) fun ω => Sum.rec (φ ω) fun p => convexMeasureDef_462 p ω where
  one ω := (ite_eq_left fun _ => rfl).trans (h.one ω)
  zero ω z hz := by
    by_contra hn
    simp only [TensorLiouvilleTellNs.tensorLiouvilleDef_14, ite_eq_right_iff, Classical.not_imp] at hn
    refine hz (funext fun l => ?_)
    rcases l with l | p
    · exact congrFun (h.core_arithmetic_exists_lem_304 hn.2) l
    · exact hn.1 p
  wt l x := by
    rcases l with l | l
    exacts [h.wt l x, rfl]

end CoreArithmeticNs3032

theorem tensor_liouville_eq_lem_450 (I : Finset matrixDef_658) (j : ℕ) (x : ConvexMeasureNs406 matrixDef_658) (E : Finset ℝ) :
    CoreArithmeticNs3032 (tensorLiouvilleDef_180 I j x E) fun ω => Option.rec ω fun e => ω.convexMeasureDef_462 (x e) where
  one _ := ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero ω z hz := ite_eq_right fun h => hz (funext fun l => by
    rcases l with _ | e
    exacts [h.1, h.2 e])
  wt _ _ := rfl

theorem core_arithmetic_eq_lem_7634 {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) :
    CoreArithmeticNs3032 (IsTensorLiouvillePropPred10 n j ξ) fun ω => Option.rec ω ω where
  one _ := ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero ω z hz := ite_eq_right fun h => hz (funext fun l => by
    rcases l with _ | i
    exacts [h.1, h.2 i])
  wt _ _ := rfl

def CombinatoricsGraphNs772 [Fintype A] (e e' : TensorLiouvilleTellNs A) : Prop := e.TensorLiouvilleTellNs2 e' ∧ e'.TensorLiouvilleTellNs2 e

theorem CombinatoricsGraphNs772.up [Fintype A] {e e' : TensorLiouvilleTellNs A} (h : CombinatoricsGraphNs772 e e') (c : ℝ) : CombinatoricsGraphNs772 (e.up c) (e'.up c) :=
  ⟨h.1.up c, h.2.up c⟩

theorem CombinatoricsGraphNs772.mul [Fintype A] [Fintype B] {e e' : TensorLiouvilleTellNs A} {f f' : TensorLiouvilleTellNs B} (h : CombinatoricsGraphNs772 e e') (h' : CombinatoricsGraphNs772 f f') :
    CombinatoricsGraphNs772 (e.mul f) (e'.mul f') := ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem core_arithmetic_eq_of_matrix_lem_498 [Fintype A] {ι κ : Type} [Fintype ι] [Fintype κ] (F : Flat) {s G : ℝ} (hG : 0 < G)
    {b b' : κ → TensorLiouvilleTellNs A} {a a' : ι → TensorLiouvilleTellNs A} (hb : ∀ k, CombinatoricsGraphNs772 (b k) (b' k)) (ha : ∀ i, CombinatoricsGraphNs772 (a i) (a' i))
    (m : Matrix κ ι ℚ) : (poly_exists_lem_16 s b a m).ex F G = (poly_exists_lem_16 s b' a' m).ex F G :=
  le_antisymm (tensor_liouville_le_of_matrix_lem_2 F hG (fun k => (hb k).1) (fun i => (ha i).1) m)
    (tensor_liouville_le_of_matrix_lem_2 F hG (fun k => (hb k).2) (fun i => (ha i).2) m)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureGlueNs
