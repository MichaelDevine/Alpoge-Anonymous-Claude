import Proofs.WittVector.WittMatrixDet14
import Proofs.WittVector.WittMatrixDet20
import Proofs.WittVector.WittMatrixDet19
import Proofs.WittVector.MeasureWittMatrix5

section

open Filter
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096 (aux_sym_7087 auxDef_4375 AuxNs5727)

namespace AuxNs1611

variable {p : ℕ} [Fact p.Prime]

open AuxNs3212

theorem aux_eq_lem_8817 {σ : Type} [DecidableEq σ] (α γ : σ) :
    matrixDef_228 α γ (0 : AuxNs265 p) = 1 := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixDef_228, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp [matrixDef_228, Matrix.updateRow_ne hk]

theorem witt_matrix_lem_5 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
    (h : α ≠ γ) (i : ℕ)
    (t : (aux_sym_1256.aux_sym_7932 p)ˣ) :
    matrixDef_228 α γ ((p : AuxNs265 p) ^ i) * Matrix.diagonal
        (Function.update 1 γ (WittVector.teichmuller p (t : aux_sym_1256.aux_sym_7932 p))) =
      Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : aux_sym_1256.aux_sym_7932 p))) *
        matrixDef_228 α γ ((p : AuxNs265 p) ^ i * WittVector.teichmuller p (t : aux_sym_1256.aux_sym_7932 p)) := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hk : k = α
  · subst hk
    by_cases hl : l = γ
    · subst hl
      simp [matrixDef_228, h, mul_comm]
    · simp [matrixDef_228, Pi.single_apply, hl, h]
  · simp [matrixDef_228, Matrix.updateRow_ne hk, Matrix.one_apply, Function.update_apply]
    split_ifs <;> simp_all

theorem aux_lem_10725 {σ : Type} [DecidableEq σ] (α γ : σ) (i : ℕ) :
    (matrixDef_228 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → AuxNs265 p) =
        matrixDef_228 α γ ((p : AuxNs265 p) ^ i) := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixDef_228, Pi.single_apply]
  · simp [matrixDef_228, Matrix.updateRow_ne hk, Matrix.one_apply]

omit [Fact p.Prime] in
theorem zmod_sum_lem_4 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ) {n : ℕ}
    (E : σ → aux_sym_1797 → ZMod (p ^ n)) :
    (fun k ω => ∑ β, ((matrixDef_228 α γ ((p : ℤ) ^ i) k β : ℤ) : ZMod (p ^ n)) * E β ω) =
      Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * 1 * E γ ω := by
  funext k ω
  by_cases hk : k = α
  · subst hk
    simp [matrixDef_228, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [matrixDef_228, Matrix.one_apply, hk]

theorem of_zmod_lem_71 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {E : σ → aux_sym_1797 → ZMod q}
    (hE : AuxNs2909 fun ω k => E k ω) {α γ : σ} (h : α ≠ γ) (c : ZMod q) :
    AuxNs2909 fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω := by
  let f : (σ → ZMod q) ≃ (σ → ZMod q) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk]
      right_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk] }
  have e : (fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω) = f ∘ fun ω k =>
      E k ω := by
    funext ω k
    by_cases hk : k = α
    · subst hk
      simp [f]
    · simp [f, hk]
  rw [e]
  exact hE.comp (aux_sym_1256.aux_lem_18682 f)

end AuxNs1611

open AuxNs1611 AuxNs3212 in
theorem aux_lem_32700 : AuxNs1611 := by
  intro lim h_step_14193 hTU p _ _ W n ζ ξ κ hn hp hex hR hT σ _ _ E a α γ i t aux_sym_8036 hE h_step_21305
  show ξ E (matrixDef_228 α γ ((p : AuxNs265 p) ^ i * WittVector.teichmuller p t)) a = ζ E a
  have frame : ∀ c : AuxNs265 p, AuxNs564 (matrixDef_228 α γ c) := fun c =>
    AuxNs5594.of_matrix_det_lem_2 _ (by rw [det_eq_lem_25 aux_sym_8036]; exact isUnit_one)
  have hU := of_zmod_lem_71 hE aux_sym_8036 ((p : ZMod (p ^ n)) ^ i * 1)
  have sum := zmod_sum_lem_4 (p := p) aux_sym_8036 i E
  have int : ξ E (matrixDef_228 α γ ((p : AuxNs265 p) ^ i)) a = ζ E a := by
    have hU' := (congrArg (fun Z : σ → aux_sym_1797 → ZMod (p ^ n) => AuxNs2909 fun ω k => Z k ω) sum).mpr hU
    have pull := hR.pull E (matrixDef_228 α γ ((p : ℤ) ^ i)) 1 a hE hU'
        (AuxNs5594.of_matrix_det_lem_2 1 (by simp))
    have e : 1 * (matrixDef_228 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → AuxNs265 p) =
        matrixDef_228 α γ ((p : AuxNs265 p) ^ i) := by
      rw [Matrix.one_mul, aux_lem_10725]
    exact (congrArg (fun M => ξ E M a) e).symm.trans <| pull.symm.trans <|
      (congrArg (fun Z => ξ Z 1 a) sum).trans <| (hR.base _ a hU).trans
          (hR.aux_sym_4519 E a α γ i 1 aux_sym_8036 hE h_step_21305)
  by_cases ht : t = 0
  · subst ht
    have e : matrixDef_228 α γ ((p : AuxNs265 p) ^ i * WittVector.teichmuller p 0) = 1 := by
      rw [WittVector.teichmuller_zero, mul_zero, aux_eq_lem_8817]
    exact (congrArg (fun M => ξ E M a) e).trans (hR.base E a hE)
  set u : (aux_sym_1256.aux_sym_7932 p)ˣ := Units.mk0 t ht
  have aux_sym_8463 : WittVector.teichmuller p t = WittVector.teichmuller p (u : aux_sym_1256.aux_sym_7932 p) := rfl
  have diag : ∀ E' : σ → aux_sym_1797 → ZMod (p ^ n), AuxNs2909 (fun ω k => E' k ω) →
      ξ E' (Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : aux_sym_1256.aux_sym_7932 p))))
          a = ζ E' a := by
    intro E' h_step_42058
    have h := hTU lim p W n ζ ξ κ hn hp hex hR hT E' a
        (Function.update (1 : σ → (aux_sym_1256.aux_sym_7932 p)ˣ) γ u) h_step_42058
    have e : (Matrix.diagonal fun k => WittVector.teichmuller p
        ((Function.update (1 : σ → (aux_sym_1256.aux_sym_7932 p)ˣ) γ u k : (aux_sym_1256.aux_sym_7932 p)ˣ) :
            aux_sym_1256.aux_sym_7932 p)) =
        Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : aux_sym_1256.aux_sym_7932 p))) := by
      congr 1
      funext k
      by_cases hk : k = γ
      · subst hk
        simp
      · simp [hk]
    exact (congrArg (fun M => ξ E' M a) e).symm.trans h
  have move := h_step_14193 lim p W n ζ ξ κ hn hp hex hR hT _ a
      (AuxNs1313.witt_matrix_lem_6 γ u) diag E _ hE
    (frame ((p : AuxNs265 p) ^ i * WittVector.teichmuller p (u : aux_sym_1256.aux_sym_7932 p)))
  have e : Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : aux_sym_1256.aux_sym_7932 p))) *
      matrixDef_228 α γ ((p : AuxNs265 p) ^ i * WittVector.teichmuller p (u : aux_sym_1256.aux_sym_7932 p)) =
      aux_sym_4969 γ u (matrixDef_228 α γ ((p : AuxNs265 p) ^ i)) := by
    rw [← witt_matrix_lem_5 aux_sym_8036 i u, AuxNs1313.witt_matrix_lem_4]
  obtain ⟨N, keep, tor⟩ := hR.aux_sym_2624 E γ hE
  have h := tor (matrixDef_228 α γ ((p : AuxNs265 p) ^ i)) a u (frame _)
  beta_reduce at h keep
  rw [int] at h
  rw [aux_sym_8463]
  exact move.symm.trans <| (congrArg (fun M => ξ E M a) e).trans <| AuxNs5140.aux_eq_lem_11285
      lim N (keep a) _ h

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

end

section

open scoped NNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_5167.aux_sym_10058

namespace AuxNs3209

variable {p : ℕ} [Fact p.Prime]

theorem of_coeff_lem_17 {x : AuxNs265 p} (hx : x.coeff 0 = 0) : (p : AuxNs265 p) ∣ x := by
  have aux_sym_5181 : x ∈ RingHom.ker (WittVector.constantCoeff : AuxNs265 p →+* aux_sym_1256.aux_sym_7932 p) := by
    rw [RingHom.mem_ker, WittVector.constantCoeff_apply, hx]
  rwa [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at aux_sym_5181

def wittRingHomDef_11 {u : AuxNs265 p} (hu : IsUnit u) : (aux_sym_1256.aux_sym_7932 p)ˣ :=
  (hu.map (WittVector.constantCoeff : AuxNs265 p →+* aux_sym_1256.aux_sym_7932 p)).unit

theorem coeff_lem_69 {u : AuxNs265 p} (hu : IsUnit u) : (wittRingHomDef_11 hu : aux_sym_1256.aux_sym_7932 p) =
    u.coeff 0 := by
  simp [wittRingHomDef_11, WittVector.constantCoeff_apply]

def wittDef_34 {u : AuxNs265 p} (hu : IsUnit u) : AuxNs265 p :=
  WittVector.teichmuller p (((wittRingHomDef_11 hu)⁻¹ : (aux_sym_1256.aux_sym_7932 p)ˣ) : aux_sym_1256.aux_sym_7932 p) * u

theorem witt_eq_lem_28 {u : AuxNs265 p} (hu : IsUnit u) :
    WittVector.teichmuller p (wittRingHomDef_11 hu : aux_sym_1256.aux_sym_7932 p) * wittDef_34 hu = u := by
  rw [wittDef_34, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem coeff_eq_lem_95 {u : AuxNs265 p} (hu : IsUnit u) : (wittDef_34 hu).coeff 0 = 1 := by
  rw [← WittVector.constantCoeff_apply, wittDef_34, map_mul, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, WittVector.constantCoeff_apply, ← coeff_lem_69 hu,
        Units.inv_mul]

theorem aux_lem_2360 {u : AuxNs265 p} (hu : IsUnit u) : (p : AuxNs265 p) ∣ wittDef_34 hu - 1 := by
  apply of_coeff_lem_17
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply,
      coeff_eq_lem_95, sub_self]

theorem aux_lem_20072 {u : AuxNs265 p} (hu : IsUnit u) : IsUnit (wittDef_34 hu) :=
  ((wittRingHomDef_11 hu)⁻¹.isUnit.map (WittVector.teichmuller p)).mul hu

theorem matrix_of_coeff_lem {A σ : Type} [DecidableEq σ] [Fintype σ] {v : σ → AuxNs265 p}
    (aux_sym_6589 : ∀ α, (v α).coeff 0 = 1) {w : Matrix σ A (AuxNs265 p)} (hw : AuxNs564 w) :
             AuxNs564 (Matrix.diagonal v * w) := by
  have hrows : (fun α l => ((Matrix.diagonal v * w) α l).coeff 0) = fun α l => (w α l).coeff 0 := by
    funext α l
    rw [Matrix.diagonal_mul, ← WittVector.constantCoeff_apply, map_mul,
        WittVector.constantCoeff_apply, aux_sym_6589, one_mul,
      WittVector.constantCoeff_apply]
  unfold AuxNs564
  rw [hrows]
  exact hw

end AuxNs3209

open AuxNs3209 in
theorem aux_sym_5723 : AuxNs3209 := by
  intro h_step_10567 h_step_21275 h_step_12002 h_step_17529 p _ _ W n ζ ξ κ hn hp2 hex h_step_44887 hT A σ _ _ _ Z w a u aux_sym_5944 hw hu
  classical
  set t : σ → (aux_sym_1256.aux_sym_7932 p)ˣ := fun α => wittRingHomDef_11 (hu α)
  set v : σ → AuxNs265 p := fun α => wittDef_34 (hu α)
  have h_step_47478 : (Matrix.of fun α l => u α * w α l) =
      Matrix.diagonal (fun α => WittVector.teichmuller p (t α : aux_sym_1256.aux_sym_7932 p)) *
          (Matrix.diagonal v * w) := by
    ext α l
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, ← mul_assoc,
        witt_eq_lem_28]
  have h_step_51243 : IsUnit (Matrix.diagonal fun α =>
      WittVector.teichmuller p (t α : aux_sym_1256.aux_sym_7932 p)).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => (t α).isUnit.map (WittVector.teichmuller p)
  have h_step_39123 : IsUnit (Matrix.diagonal v).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => aux_lem_20072 (hu α)
  rw [h_step_47478, h_step_21275 h_step_10567 p W n ζ ξ κ hn hp2 hex h_step_44887 hT _ a h_step_51243
      (fun E hE => h_step_12002 h_step_10567 p W n ζ ξ κ hn hp2 hex h_step_44887 hT E a t hE) Z _ aux_sym_5944
      (matrix_of_coeff_lem (fun α => coeff_eq_lem_95 (hu α)) hw),
    h_step_21275 h_step_10567 p W n ζ ξ κ hn hp2 hex h_step_44887 hT _ a h_step_39123
      (fun E hE => h_step_17529 h_step_10567 p W n ζ ξ κ hn hp2 hex h_step_44887 hT E a v hE fun α =>
          aux_lem_2360 (hu α)) Z w aux_sym_5944 hw]

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ}

def aux_sym_4389 {A : Type} (r : A → AuxNs265 p) : Matrix Unit A (AuxNs265 p) := Matrix.of fun _ => r

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

def AuxNs501 : Prop := primeDef_21 fun ζ ξ κ => MatrixZmodNnrealStruct ζ ξ κ → ∀ l, matrixZmodDistDef_4 ξ l →
    matrixZmodDistDef_2 ξ l

def AuxNs4909 : Prop := AuxNs3848 → primeDef_21 fun {p} _ _ _ {n} ζ ξ κ => MatrixZmodNnrealStruct ζ ξ κ →
  ∀ κ₁ l, ZmodDistNnrealStruct ζ κ κ₁ l → ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z Z' : A → aux_sym_1797 → ZMod (p ^ n)) (V : B → aux_sym_1797 → ZMod (p ^ n)),
    AuxNs2909 (fun ω α => Sum.elim Z V α ω) → AuxNs2909 (fun ω α => Sum.elim Z' V α ω) →
    (∀ b, ∃ N, matrixZmodDef_40 ζ ξ (Sum.elim Z V) (.inr b) N ∧
        matrixZmodDef_40 ζ ξ (Sum.elim Z' V) (.inr b) N) →
    ∀ (b : B) (k : A) (c : ℕ) (t : aux_sym_1256.aux_sym_7932 p) (j : Fin n),
      dist (ξ (Sum.elim Z V) (aux_sym_9448 b k c t) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) (aux_sym_9448 b k c t) (Pi.single ((), j) 1)) ≤
            4 * l * √(aux_sym_1256.H fun ω => Z k ω - Z' k ω)

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249.AuxNs1028 aux_sym_5167.aux_sym_10058

def AuxNs3449 : Prop := AuxNs3848 → wittPrimeFinsetDef_3 → AuxNs3574 → AuxNs4909 →
  primeDef_21 fun ζ ξ κ => MatrixZmodNnrealStruct ζ ξ κ → ∀ κ₁ l, ZmodDistNnrealStruct ζ κ κ₁ l → matrixZmodDistDef_4 ξ l

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_5167.aux_sym_10058

theorem aux_lem_11965 (digits : wittPrimeFinsetDef_3) (aux_sym_5298 : AuxNs3574) (leaf : AuxNs4909)
    (aux_sym_4389 : AuxNs3449) (reduce : AuxNs501) : auxDef_541 := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule fr κ₁ l hz
  exact reduce p W n ζ ξ κ hn hp ex rule fr l
    (aux_sym_4389 lim digits aux_sym_5298 leaf p W n ζ ξ κ hn hp ex rule fr κ₁ l hz)

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

namespace AuxNs501

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n}
  {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ}

theorem dist_sum_le_of_matrix_lem (rule : MatrixZmodNnrealStruct ζ ξ κ) {l : ℝ≥0} (one : matrixZmodDistDef_4 ξ l) {A σ : Type}
    [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z Z' : A → aux_sym_1797 → ZMod (p ^ n))
        (w : Matrix σ A (AuxNs265 p))
    (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (hZ' : AuxNs2909 fun ω α => Z' α ω) (hw : AuxNs564 w) (x : σ × Fin n) :
    dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
      4 * (l * n) * ∑ α, √(aux_sym_1256.H fun ω => Z α ω - Z' α ω) := by
  let i : Unit ↪ σ := ⟨fun _ => x.1, fun _ _ _ => rfl⟩
  have aux_sym_9426 : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (Pi.single x 1 : σ × Fin n → ℝ≥0) q = 0 := by
    intro q hq
    have aux_sym_8036 : q ≠ x := fun h => hq ⟨(), (congrArg Prod.fst h).symm⟩
    exact Pi.single_eq_of_ne aux_sym_8036 1
  have restrict : (fun q : Unit × Fin n => (Pi.single x 1 : σ × Fin n → ℝ≥0) (i q.1, q.2)) =
      Pi.single ((), x.2) 1 := by
    funext q
    obtain ⟨⟨⟩, j⟩ := q
    show (Pi.single x 1 : σ × Fin n → ℝ≥0) (x.1, j) =
        (Pi.single ((), x.2) 1 : Unit × Fin n → ℝ≥0) ((), j)
    rw [Pi.single_apply, Pi.single_apply]
    exact if_congr (by simp [Prod.ext_iff]) rfl rfl
  have frame : AuxNs564 (w.submatrix i id) := hw.comp i i.injective
  rw [rule.sub Z w i _ aux_sym_5944 hw aux_sym_9426, rule.sub Z' w i _ hZ' hw aux_sym_9426, restrict]
  exact one Z Z' _ x.2 aux_sym_5944 hZ' frame

theorem aux_lem_16921 (rule : MatrixZmodNnrealStruct ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Y : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) (hY : AuxNs2909 fun ω α => Y α ω)
    (hw : AuxNs564 w) :
    ξ Y w 0 = (0 : ℝ≥0) • ξ Y w 0 := by
  have h := rule.smul Y w (0 : ℝ≥0) (0 : σ × Fin n → ℝ≥0) hY hw
  rwa [_root_.smul_zero] at h

theorem aux_le_lem_87 (rule : MatrixZmodNnrealStruct ζ ξ κ) {l : ℝ≥0} (one : matrixZmodDistDef_4 ξ l) {A σ : Type}
    [Fintype A]
    [DecidableEq A] [Fintype σ] (Z Z' : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p))
        (a : σ × Fin n → ℝ≥0)
    (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (hZ' : AuxNs2909 fun ω α => Z' α ω) (hw : AuxNs564 w) :
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α,
        √(aux_sym_1256.H fun ω => Z α ω - Z' α ω) := by
  classical
  set S := ∑ α, √(aux_sym_1256.H fun ω => Z α ω - Z' α ω)
  have key : ∀ s : Finset (σ × Fin n), dist (ξ Z w fun q => if q ∈ s then a q else 0)
      (ξ Z' w fun q => if q ∈ s then a q else 0) ≤ 4 * (l * n * ∑ x ∈ s, (a x : ℝ)) * S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : (fun q : σ × Fin n => if q ∈ (∅ : Finset (σ × Fin n)) then a q else 0) = 0 := by
        funext q
        simp
      rw [e, aux_lem_16921 rule Z w aux_sym_5944 hw, aux_lem_16921 rule Z' w hZ' hw, aux_sym_10020.dist_eq_of_nnreal_lem]
      simp
    | insert x s hx ih =>
      have e : (fun q => if q ∈ insert x s then a q else 0) =
          a x • (Pi.single x 1 : σ × Fin n → ℝ≥0) + fun q => if q ∈ s then a q else 0 := by
        funext q
        by_cases h : q = x
        · subst h
          simp [hx]
        · simp [h]
      rw [e, rule.add Z w _ _ aux_sym_5944 hw, rule.add Z' w _ _ hZ' hw, rule.smul Z w _ _ aux_sym_5944 hw,
          rule.smul Z' w _ _ hZ' hw,
        Finset.sum_insert hx]
      refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
      rw [aux_sym_10020.dist_eq_of_nnreal_lem]
      have h2 : (a x : ℝ) * dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
          a x * (4 * (l * n) * S) :=
        mul_le_mul_of_nonneg_left (dist_sum_le_of_matrix_lem rule one Z Z' w aux_sym_5944 hZ' hw x) (a x).2
      nlinarith [h2, ih]
  have e : (fun q => if q ∈ (Finset.univ : Finset (σ × Fin n)) then a q else 0) = a := by
    funext q
    simp
  simpa [e] using key Finset.univ

end AuxNs501

theorem aux_lem_1041 : AuxNs501 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ rule l one A σ _ _ _ Z Z' w a aux_sym_5944 hZ' hw
  exact AuxNs501.aux_le_lem_87 rule one Z Z' w a aux_sym_5944 hZ' hw

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

end
