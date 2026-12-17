import Proofs.WittVector.WittMatrixDet19
import Proofs.WittVector.WittMatrixDetLe2
import Proofs.ZMod.ZmodPrimeNnreal11
import Proofs.WittVector.WittMatrixDetEq3
import Proofs.WittVector.WittMatrixDet14

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

namespace AuxNs5759

variable {p : ℕ} {σ : Type} [DecidableEq σ]

section h_step_22916
variable [Fact p.Prime]

def aux_decl_358 (α γ : σ) (y : AuxNs265 p) : Matrix σ σ (AuxNs265 p) := 1 + Matrix.single α γ y

theorem aux_lem_25748 [Fintype σ] {α γ : σ} (aux_sym_8036 : α ≠ γ) (x y : AuxNs265 p) : aux_decl_358 α γ x * aux_decl_358 α γ y =
    aux_decl_358 α γ (x + y) := by
  simp only [aux_decl_358, add_mul, mul_add, one_mul, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ aux_sym_8036.symm, add_zero,
    Matrix.single_add]
  abel

theorem aux_lem_19874 [Fintype σ] {α γ : σ} (aux_sym_8036 : α ≠ γ) (y : AuxNs265 p) : IsUnit (aux_decl_358 α γ y) :=
  IsUnit.of_mul_eq_one (aux_decl_358 α γ (-y)) (by
      rw [aux_lem_25748 aux_sym_8036, add_neg_cancel, aux_decl_358, Matrix.single_zero, add_zero])

theorem of_matrix_lem_286 [Fintype σ] {w : Matrix σ σ (AuxNs265 p)} (h : IsUnit w) : AuxNs564 w := by
  have h' := h.map (WittVector.constantCoeff (p := p) (R := aux_sym_1256.aux_sym_7932 p)).mapMatrix
  have := Matrix.linearIndependent_rows_of_isUnit h'
  unfold AuxNs564
  convert this using 1
  funext a l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem matrix_lem_20 {α γ : σ} (aux_sym_8036 : α ≠ γ) (y : AuxNs265 p) :
    (1 : Matrix σ σ (AuxNs265 p)).updateRow α
        (Pi.single α (1 : AuxNs265 p) + y • (Pi.single γ (1 : AuxNs265 p) : σ → AuxNs265 p)) =
      aux_decl_358 α γ y := by
  refine Matrix.ext fun r c => ?_
  by_cases hr : r = α
  · subst hr
    by_cases hc : c = r
    · subst hc; simp [aux_decl_358, Matrix.updateRow_apply, aux_sym_8036.symm]
    · by_cases hc' : c = γ
      · subst hc'; simp [aux_decl_358, Matrix.updateRow_apply, hc, Matrix.one_apply_ne aux_sym_8036]
      · simp [aux_decl_358, Matrix.updateRow_apply, hc, hc', Ne.symm hc, Ne.symm hc']
  · simp [aux_decl_358, Matrix.updateRow_apply, hr, Ne.symm hr]

def matrixDef_91 (α γ : σ) (c : ℤ) : Matrix σ σ ℤ := 1 + Matrix.single α γ c

theorem aux_eq_lem_5821 (α γ : σ) (c : ℤ) :
    (matrixDef_91 α γ c).map (Int.cast : ℤ → AuxNs265 p) = aux_decl_358 α γ (c : AuxNs265 p) := by
  refine Matrix.ext fun r c => ?_
  simp only [matrixDef_91, aux_decl_358, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem zmod_sum_lem [Fintype σ] {n : ℕ} (E : σ → aux_sym_1797 → ZMod (p ^ n)) {α γ : σ} (aux_sym_8036 : α ≠ γ)
    (c : ℕ) :
    (fun β ω => ∑ δ, ((matrixDef_91 α γ ((p : ℤ) ^ c)) β δ : ZMod (p ^ n)) * E δ ω) =
      Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ c * 1 * E γ ω) := by
  funext β ω
  by_cases hβ : β = α
  · subst hβ
    simp [matrixDef_91, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_mul,
        Finset.sum_add_distrib]
  · simp [matrixDef_91, hβ, Ne.symm hβ, Matrix.add_apply, Matrix.one_apply]

theorem le_of_nnreal_lem_55 {n : ℕ} (b : Fin n → ℝ≥0) {l l' : ℕ} (h : l ≤ l') : aux_sym_5807 b l' ≤ aux_sym_5807 b l := by
  unfold aux_sym_5807
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 <;> first | exact le_rfl | positivity | omega

def auxDef_226 (γ : σ) (s : AuxNs265 p) (w : Matrix σ σ (AuxNs265 p)) : Matrix σ σ (AuxNs265 p) :=
  Matrix.of fun r c => (if r = γ then s else 1) * w r c

theorem of_matrix_lem_117 [Fintype σ] (γ : σ) {s : AuxNs265 p} (hs : IsUnit s) {w : Matrix σ σ (AuxNs265 p)}
    (hw : IsUnit w) :
    IsUnit (auxDef_226 γ s w) := by
  have e : auxDef_226 γ s w = Matrix.diagonal (fun r => if r = γ then s else 1) * w := by
    refine Matrix.ext fun r c => ?_
    simp [auxDef_226, Matrix.diagonal_mul]
  rw [e]
  refine IsUnit.mul ((Matrix.isUnit_diagonal).2 (Pi.isUnit_iff.2 fun r => ?_)) hw
  split_ifs
  · exact hs
  · exact isUnit_one

theorem witt_lem_7 {α γ : σ} (aux_sym_8036 : α ≠ γ) (t : (aux_sym_1256.aux_sym_7932 p)ˣ) (z : AuxNs265 p) :
    aux_sym_4969 γ t (auxDef_226 γ (WittVector.teichmuller p
        ((t⁻¹ : (aux_sym_1256.aux_sym_7932 p)ˣ) : aux_sym_1256.aux_sym_7932 p)) (aux_decl_358 α γ z)) =
      aux_decl_358 α γ (z * WittVector.teichmuller p (t : aux_sym_1256.aux_sym_7932 p)) := by
  have ht : WittVector.teichmuller p (t : aux_sym_1256.aux_sym_7932 p) * WittVector.teichmuller p
      ((t⁻¹ : (aux_sym_1256.aux_sym_7932 p)ˣ) : aux_sym_1256.aux_sym_7932 p) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  simp only [Units.val_inv_eq_inv_val] at ht
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr
      simp only [aux_sym_4969, auxDef_226, aux_decl_358, Matrix.of_apply, Matrix.add_apply,
          Matrix.single_apply, ite_true, aux_sym_8036,
        false_and, ite_false, add_zero, Matrix.one_apply_eq, mul_one, Units.val_inv_eq_inv_val]
      exact ht
    · by_cases h_step_26456 : r = α
      · subst h_step_26456; simp [aux_sym_4969, auxDef_226, aux_decl_358, Matrix.single_apply, hr, mul_comm]
      · simp [aux_sym_4969, auxDef_226, aux_decl_358, Matrix.single_apply, hr, Ne.symm h_step_26456,
            Matrix.one_apply_ne hr]
  · by_cases hr : r = γ
    · subst hr; simp [aux_sym_4969, auxDef_226, aux_decl_358, Matrix.single_apply, hc, Ne.symm hc,
          Matrix.one_apply_ne (Ne.symm hc)]
    · simp [aux_sym_4969, auxDef_226, aux_decl_358, Matrix.single_apply, hc, Ne.symm hc, hr]

theorem witt_matrix_lem_7 (γ : σ) (t : (aux_sym_1256.aux_sym_7932 p)ˣ) :
    aux_sym_4969 γ t (1 : Matrix σ σ (AuxNs265 p)) =
        auxDef_226 γ (WittVector.teichmuller p (t : aux_sym_1256.aux_sym_7932 p)) 1 := by
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr; simp [aux_sym_4969, auxDef_226]
    · simp [aux_sym_4969, auxDef_226, hr, Matrix.one_apply_ne hr]
  · by_cases hr : r = c
    · subst hr; simp [aux_sym_4969, auxDef_226, hc]
    · simp [aux_sym_4969, auxDef_226, hc, Matrix.one_apply_ne hr]

end h_step_22916

section Rule
variable [Fact p.Prime] [Fintype σ]
variable [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n}

theorem eq_of_matrix_zmod_lem_49 (hU : zmodDef_271 ξ) (E : σ → aux_sym_1797 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (γ : σ)
    {s : AuxNs265 p}
    (hs : IsUnit s) {w : Matrix σ σ (AuxNs265 p)} (hE : AuxNs2909 fun ω β => E β ω) (hw : IsUnit w) :
    ξ E (auxDef_226 γ s w) a = ξ E w a :=
  hU E w a (fun r => if r = γ then s else 1) hE (of_matrix_lem_286 hw) fun r => by
    split_ifs
    · exact hs
    · exact isUnit_one

theorem zmod_le_of_nnreal_lem_4 (lim : AuxNs3848) (hξ : MatrixZmodSumStruct ζ ξ) (hU : zmodDef_271 ξ) (a : σ × Fin n → ℝ≥0)
    {α γ : σ}
    (aux_sym_8036 : α ≠ γ) (i : ℕ) (h_step_21305 : ∀ m, aux_sym_5807 (fun j => a (α, j)) (m + i) ≤ aux_sym_5807 (fun j => a (γ, j)) m)
    (k : ℕ) :
    ∀ j, n ≤ j + k → ∀ (E : σ → aux_sym_1797 → ZMod (p ^ n)) (χ : AuxNs265 p), (AuxNs2909 fun ω β => E β ω) →
      ξ E (aux_decl_358 α γ ((p : AuxNs265 p) ^ (i + j) * χ)) a = ζ E a := by
  induction k with
  | zero =>
    intro j hj E χ hE
    rw [hξ.congr E _ 1 a hE (of_matrix_lem_286 (aux_lem_19874 aux_sym_8036 _)) ?_, hξ.base E a hE]
    intro r c
    have e : aux_decl_358 α γ ((p : AuxNs265 p) ^ (i + j) * χ) r c - (1 : Matrix σ σ (AuxNs265 p)) r c =
        Matrix.single α γ ((p : AuxNs265 p) ^ (i + j) * χ) r c := by
      simp [aux_decl_358]
    rw [e, Matrix.single_apply]
    split_ifs
    · exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
    · exact dvd_zero _
  | succ k ih =>
    intro j hj E χ hE
    obtain ⟨t, χ', hχ'⟩ := aux_lem_11227 p 1 χ
    simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul] at hχ'
    have hχ : χ = WittVector.teichmuller p (t 0) + p * χ' := by rw [← hχ']; ring1
    by_cases h0 : t 0 = 0
    · have e : (p : AuxNs265 p) ^ (i + j) * χ = (p : AuxNs265 p) ^ (i + (j + 1)) * χ' := by
        rw [hχ, h0, WittVector.teichmuller_zero]; ring1
      rw [e]
      exact ih (j + 1) (by omega) E χ' hE
    set u : (aux_sym_1256.aux_sym_7932 p)ˣ := Units.mk0 (t 0) h0
    set s : AuxNs265 p := WittVector.teichmuller p ((u⁻¹ : (aux_sym_1256.aux_sym_7932 p)ˣ) : aux_sym_1256.aux_sym_7932 p)
    have aux_sym_1270 : WittVector.teichmuller p (u : aux_sym_1256.aux_sym_7932 p) * s = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hs : IsUnit s := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact aux_sym_1270)
    set z : AuxNs265 p := (p : AuxNs265 p) ^ (i + j) + (p : AuxNs265 p) ^ (i + (j + 1)) * (χ' * s)
    have hz : z * WittVector.teichmuller p (u : aux_sym_1256.aux_sym_7932 p) = (p : AuxNs265 p) ^ (i + j) * χ := by
      rw [hχ]
      have hts' := aux_sym_1270
      simp only [u, Units.val_mk0] at hts'
      simp only [z, u, Units.val_mk0]
      linear_combination ((p : AuxNs265 p) ^ (i + (j + 1)) * χ') * hts'
    have hF := zmod_sum_lem (p := p) E aux_sym_8036 (i + j)
    have h_step_42058 : AuxNs2909 fun ω β => ∑ δ, ((matrixDef_91 α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E
        δ ω := by
      have hF' : ∀ β ω, ∑ δ, ((matrixDef_91 α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω =
          Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ (i + j) * 1 * E γ ω) β ω :=
              fun β ω =>
        congrFun (congrFun hF β) ω
      simp only [hF']
      convert AuxNs4032.aux_lem_15142 hE aux_sym_8036 isUnit_one ((p : ZMod (p ^ n)) ^ (i + j) * 1) using 3
      simp [Function.update_apply]
    have h_step_38568 : ∀ m, aux_sym_5807 (fun l => a (α, l)) (m + (i + j)) ≤ aux_sym_5807 (fun l => a (γ, l)) m := fun m =>
      (le_of_nnreal_lem_55 _ (by omega)).trans (h_step_21305 m)
    have hmid : ξ E (aux_decl_358 α γ z) a = ζ E a := by
      have e : aux_decl_358 α γ z = aux_decl_358 α γ ((p : AuxNs265 p) ^ (i + (j + 1)) * (χ' * s)) *
          (matrixDef_91 α γ ((p : ℤ) ^ (i + j))).map (Int.cast : ℤ → AuxNs265 p) := by
        have hz' : (p : AuxNs265 p) ^ (i + (j + 1)) * (χ' * s) +
            (((p : ℤ) ^ (i + j) : ℤ) : AuxNs265 p) = z := by
          simp only [z]; push_cast; ring
        rw [aux_eq_lem_5821, aux_lem_25748 aux_sym_8036, hz']
      rw [e, ← hξ.pull E _ _ a hE h_step_42058 (of_matrix_lem_286 (aux_lem_19874 aux_sym_8036 _)),
        ih (j + 1) (by omega) _ (χ' * s) h_step_42058, hF, hξ.aux_sym_4519 E a α γ (i + j) 1 aux_sym_8036 hE h_step_38568]
    obtain ⟨N, -, hN⟩ := hξ.aux_sym_2624 E γ hE
    have hA := hN (auxDef_226 γ s (aux_decl_358 α γ z)) a u
        (of_matrix_lem_286 (of_matrix_lem_117 γ hs (aux_lem_19874 aux_sym_8036 z)))
    beta_reduce at hA
    rw [witt_lem_7 aux_sym_8036, hz, eq_of_matrix_zmod_lem_49 hU E a γ hs hE (aux_lem_19874 aux_sym_8036 z),
        hmid] at hA
    have hB := hN (1 : Matrix σ σ (AuxNs265 p)) a u (of_matrix_lem_286 isUnit_one)
    beta_reduce at hB
    rw [witt_matrix_lem_7, eq_of_matrix_zmod_lem_49 hU E a γ (IsUnit.of_mul_eq_one _ aux_sym_1270) hE isUnit_one,
      hξ.base E a hE] at hB
    exact (lim p W.M _).2.1 _ _ hA hB

end Rule

end AuxNs5759

open AuxNs5759 in
theorem aux_lem_33285 : AuxNs5759 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hξ _ hU σ _ _ E a α γ i χ aux_sym_8036 hE h_step_21305
  rw [matrix_lem_20 aux_sym_8036]
  simpa using zmod_le_of_nnreal_lem_4 lim hξ hU a aux_sym_8036 i h_step_21305 n 0 (by omega) E χ hE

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

namespace AuxNs4909

variable {p : ℕ} [Fact p.Prime]

theorem dist_eq_lem_150 {L : Type*} [aux_sym_7861 L] (e : aux_sym_4249.AuxNs4096.AuxNs723 L) (x y : aux_sym_6440 L) :
    dist (e • x) (e • y) = dist x y :=
  aux_sym_6440.dist_eq_lem_48 _ _ _ (aux_sym_4249.AuxNs4096.AuxNs723.aux_sym_3973 e x y)

def aux_sym_11013 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (d : ℤ) :
    Matrix Unit (A ⊕ B) ℤ :=
  Matrix.of fun _ x => (Pi.single (Sum.inr b) 1 : A ⊕ B → ℤ) x + d *
      (Pi.single (Sum.inl l) 1 : A ⊕ B → ℤ) x

theorem zmod_sum_eq_lem_8 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ}
    (b : B) (l : A) (d : ℤ)
    (Y : A ⊕ B → ZMod q) (u : Unit) :
    ∑ x, ((aux_sym_11013 b l d u x : ℤ) : ZMod q) * Y x = Y (Sum.inr b) + d * Y (Sum.inl l) := by
  simp [aux_sym_11013, add_mul, Finset.sum_add_distrib, Pi.single_apply]

theorem of_zmod_lem_127 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ}
    [NeZero q]
    {Y : A ⊕ B → aux_sym_1797 → ZMod q} (hY : AuxNs2909 fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) :
    AuxNs2909 fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω := by
  let f : (A ⊕ B → ZMod q) →+ ZMod q :=
    { toFun := fun g => g (Sum.inr b) + d * g (Sum.inl l), map_zero' := by simp,
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring }
  have hf : Function.Surjective f := fun x => ⟨Pi.single (Sum.inr b) x, by simp [f]⟩
  exact hY.comp (aux_sym_1256.aux_lem_30302 f hf)

theorem of_zmod_lem_254 {q : ℕ} [NeZero q] {E : aux_sym_1797 → ZMod q} (hE : AuxNs2909 E) : AuxNs2909 fun ω (_ : Unit) =>
    E ω := by
  let f : ZMod q →+ (Unit → ZMod q) :=
    { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g => ⟨g (), funext fun _ => rfl⟩
  exact hE.comp (aux_sym_1256.aux_lem_30302 f hf)

theorem of_coeff_lem_14 {C : Type} (w : Matrix Unit C (AuxNs265 p)) (x : C) (h : (w () x).coeff 0 ≠ 0) :
    AuxNs564 w := by
  refine linearIndependent_unique_iff.2 fun e => h ?_
  exact congrFun e x

theorem of_zmod_nnreal_lem_19 {W : aux_sym_1256.zmodPrimeDef_17 p} [NeZero p] {n : ℕ} {ζ : AuxNs5297 W n}
    {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ}
    (rule : MatrixZmodNnrealStruct ζ ξ κ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {Y : A ⊕ B → aux_sym_1797 → ZMod (p ^ n)} (hY : AuxNs2909 fun ω α => Y α ω) (b : B) (l : A) (d : ℤ)
    (a : Unit × Fin n → ℝ≥0) :
    ξ Y ((aux_sym_11013 b l d).map (Int.cast : ℤ → AuxNs265 p)) a =
      ζ (fun _ : Unit => fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω) a := by
  have hU := of_zmod_lem_254 (of_zmod_lem_127 hY b l d)
  have e : (fun (u : Unit) ω => ∑ x, ((aux_sym_11013 b l d u x : ℤ) : ZMod (p ^ n)) * Y x ω) =
      fun _ ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω :=
    funext fun u => funext fun ω => zmod_sum_eq_lem_8 b l d (fun x => Y x ω) u
  have pull := rule.pull Y (aux_sym_11013 b l d) (1 : Matrix Unit Unit (AuxNs265 p)) a hY
    (by simpa only [zmod_sum_eq_lem_8] using hU)
    (of_coeff_lem_14 _ () (by simp))
  rw [e, Matrix.one_mul, rule.base _ a hU] at pull
  exact pull.symm

theorem le_of_zmod_lem_69 {q : ℕ} {U X X' : aux_sym_1797 → ZMod q} (hX : aux_sym_1256.Loc X) (hX' : aux_sym_1256.Loc X')
    (d : ℤ) :
    aux_sym_1256.H (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) ≤ aux_sym_1256.H fun ω =>
        X ω - X' ω := by
  have e : (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) = fun ω => (d : ZMod q) * (X ω - X' ω) :=
    funext fun ω => by ring
  rw [e]
  exact aux_sym_1256.aux_le_lem_9674 ((hX.aux_sym_352 hX').aux_decl_1006 fun ω ω' h => congrArg (fun x => x.1 - x.2) h)
    fun ω ω' h => congrArg (fun x => (d : ZMod q) * x) h

theorem dist_le_of_zmod_nnreal_lem_23 {W : aux_sym_1256.zmodPrimeDef_17 p} [NeZero p] {n : ℕ} {ζ : AuxNs5297 W n}
    {ξ : matrixZmodNnrealDef_2 W n} {κ κ₁ : ℝ}
    {l : ℝ≥0} (rule : MatrixZmodNnrealStruct ζ ξ κ) (hz : ZmodDistNnrealStruct ζ κ κ₁ l) {A B : Type} [Fintype A]
        [DecidableEq A] [Fintype B]
    [DecidableEq B] {Z Z' : A → aux_sym_1797 → ZMod (p ^ n)} {V : B → aux_sym_1797 → ZMod (p ^ n)}
    (hY : AuxNs2909 fun ω α => Sum.elim Z V α ω) (hY' : AuxNs2909 fun ω α => Sum.elim Z' V α ω) (b : B)
    (k : A) (d : ℤ)
    (j : Fin n) :
    dist (ξ (Sum.elim Z V) ((aux_sym_11013 b k d).map (Int.cast : ℤ → AuxNs265 p)) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) ((aux_sym_11013 b k d).map (Int.cast : ℤ → AuxNs265 p)) (Pi.single ((), j) 1)) ≤
      4 * l * √(aux_sym_1256.H fun ω => Z k ω - Z' k ω) := by
  rw [of_zmod_nnreal_lem_19 rule hY, of_zmod_nnreal_lem_19 rule hY']
  refine (hz.mod _ _ _ (of_zmod_lem_127 hY b k d) (of_zmod_lem_127 hY' b k d)).trans ?_
  have aux_sym_5944 : aux_sym_1256.Loc fun ω => Z k ω := hY.1.aux_decl_1006 fun ω ω' e => congrFun e (Sum.inl k)
  have hZ' : aux_sym_1256.Loc fun ω => Z' k ω := hY'.1.aux_decl_1006 fun ω ω' e => congrFun e (Sum.inl k)
  have hH := le_of_zmod_lem_69 (U := V b) aux_sym_5944 hZ' d
  have hs : ∑ i, (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) ((), i) = 1 := by simp [Pi.single_apply]
  simp only [Sum.elim_inr, Sum.elim_inl, hs, NNReal.coe_one, mul_one]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH) (by positivity)

theorem aux_eq_lem_5179 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ) :
    aux_sym_9448 b k c (0 : aux_sym_1256.aux_sym_7932 p) = (aux_sym_11013 b k 0).map (Int.cast : ℤ → AuxNs265 p) := by
  ext u x
  rcases x with x | x <;> simp [aux_sym_9448, aux_sym_11013, Pi.single_apply]

theorem witt_matrix_eq_lem_3 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : (aux_sym_1256.aux_sym_7932 p)ˣ) :
    aux_sym_4969 (Sum.inr b) t (aux_sym_9448 b k c (t : aux_sym_1256.aux_sym_7932 p)) = Matrix.of fun u x =>
      WittVector.teichmuller p (t : aux_sym_1256.aux_sym_7932 p) * (aux_sym_11013 b k ((p : ℤ) ^ c)).map
          (Int.cast : ℤ → AuxNs265 p) u x := by
  ext u x
  rcases x with x | x <;> simp [aux_sym_9448, aux_sym_11013, aux_sym_4969, Pi.single_apply] <;> split_ifs <;>
      simp [mul_comm]

end AuxNs4909

open AuxNs4909 AuxNs1313 in
theorem aux_lem_3366 : AuxNs4909 := by
  intro h_step_10567 p _ _ W n ζ ξ κ _ _ _ _ rule κ₁ l hz A B _ _ _ _ Z Z' V hY hY' h_step_44887 b k c t j
  by_cases ht : t = 0
  · subst ht
    rw [aux_eq_lem_5179]
    exact dist_le_of_zmod_nnreal_lem_23 rule hz hY hY' b k 0 j
  set aux_sym_8463 : (aux_sym_1256.aux_sym_7932 p)ˣ := Units.mk0 t ht
  set r := (aux_sym_11013 b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → AuxNs265 p)
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1
  obtain ⟨N, hN, hN'⟩ := h_step_44887 b
  have h_step_38439 : AuxNs564 (aux_sym_9448 b k c t) := of_coeff_lem_14 _ (Sum.inr b) (by simp [aux_sym_9448])
  have aux_sym_10077 : AuxNs564 r := of_coeff_lem_14 _ (Sum.inr b) (by simp [r, aux_sym_11013])
  have hu : ∀ _ : Unit, IsUnit (WittVector.teichmuller p t) :=
      fun _ => aux_sym_8463.isUnit.map (WittVector.teichmuller p)
  have scale : ∀ {Y : A ⊕ B → aux_sym_1797 → ZMod (p ^ n)}, (AuxNs2909 fun ω α => Y α ω) →
      ξ Y (aux_sym_4969 (Sum.inr b) aux_sym_8463 (aux_sym_9448 b k c t)) a = ξ Y r a := fun hY => by
    rw [show t = (aux_sym_8463 : aux_sym_1256.aux_sym_7932 p) from rfl, witt_matrix_eq_lem_3]
    exact rule.unit _ _ _ _ hY aux_sym_10077 hu
  set T := fun D => aux_sym_4249.AuxNs4096.auxDef_4375 (N.tor p D (auxDef_10369 D aux_sym_8463))
  have aux_sym_8479 : ∀ {Y : A ⊕ B → aux_sym_1797 → ZMod (p ^ n)}, (AuxNs2909 fun ω α => Y α ω) →
      matrixZmodDef_40 ζ ξ Y (Sum.inr b) N →
        ∃ e : ℝ, ∀ᶠ D in atTop, aux_sym_7087 (T D • ξ Y (aux_sym_9448 b k c t) a) (ξ Y r a) (e / (p : ℝ) ^ D) :=
    fun hY hN => by
      rw [← scale hY]
      exact hN.2 (aux_sym_9448 b k c t) a aux_sym_8463 h_step_38439
  obtain ⟨c₁, h₁⟩ := aux_sym_8479 hY hN
  obtain ⟨c₂, h₂⟩ := aux_sym_8479 hY' hN'
  have h_step_34283 : ∀ (y y' : W.M.F) (e : ℝ), 0 ≤ e → aux_sym_7087 y y' e → dist y y' ≤ e :=
    fun y y' e he h => (h_step_10567 p W.M fun _ => y).2.2 y y' e W.mass he h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, h_step_41229, h_step_1551, h_step_2732, h_step_12007⟩ := (h₁.and
      (h₂.and ((eventually_filter_le_lem_107 (p := p) c₁ (half_pos hε)).and
    (eventually_filter_le_lem_107 (p := p) c₂ (half_pos hε))))).exists
  have d₁ := h_step_34283 _ _ _ (half_pos hε).le (h_step_41229.mono h_step_2732)
  have d₂ := h_step_34283 _ _ _ (half_pos hε).le (h_step_1551.mono h_step_12007)
  have bound := dist_le_of_zmod_nnreal_lem_23 rule hz hY hY' b k ((p : ℤ) ^ c) j
  rw [← dist_eq_lem_150 (T D)]
  rw [dist_comm] at d₂
  linarith [dist_triangle4 (T D • ξ (Sum.elim Z V) (aux_sym_9448 b k c t) a) (ξ (Sum.elim Z V) r a)
      (ξ (Sum.elim Z' V) r a)
    (T D • ξ (Sum.elim Z' V) (aux_sym_9448 b k c t) a)]

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

end
