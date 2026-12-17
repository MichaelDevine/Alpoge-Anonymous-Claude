import Proofs.Matrix.MatrixLinearMapComplexLe3

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.P
open aux_sym_9078 Matrix Complex
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184 aux_sym_7103)
variable {g M : ℕ} {w w' : complexDef_360 g → ℝ} {f f' : complexDef_360 g → ℂ} {n n' a b c : ℤ} {F F' : complexDef_360 g → aux_sym_3628 g} {v : complexDef_360 g}

namespace AuxNs119

def aux_sym_9930 (n a b : ℤ) (F : complexDef_360 g → aux_sym_3628 g) : Prop :=
  ∀ i j, aux_sym_2464 (fun v => (aux_sym_6 g : ℝ) ^ n * ((aux_sym_6666 v i i ^ 2) ^ a * (aux_sym_6666 v j j ^ 2) ^ b)) fun v => F v i j

theorem aux_sym_9930.T (h : aux_sym_9930 n a b F) : aux_sym_9930 n b a fun v => (F v)ᵀ := fun i j => by
  simpa only [transpose_apply, mul_comm (_ ^ a)] using h j i

variable (tm : TM)
include tm

theorem mono (h : aux_sym_2464 w f) (l : ∀ v ∈ aux_sym_6687 g, w v ≤ w' v) : aux_sym_2464 w' f := ((tm g w w' f f).2.2.1 h).1 l
theorem congr (h : aux_sym_2464 w f) (e : ∀ v ∈ aux_sym_6687 g, f v = f' v) : aux_sym_2464 w f' := ((tm g w w f f').2.2.1 h).2.1 e
theorem add (h : aux_sym_2464 w f) (h' : aux_sym_2464 w' f') : aux_sym_2464 (fun v => w v + w' v) fun v => f v + f' v :=
  (((tm g w w' f f').2.2.1 h).2.2.1 h').1
theorem mul (h : aux_sym_2464 w f) (h' : aux_sym_2464 w' f') : aux_sym_2464 (fun v => 2 * (w v * w' v)) fun v => f v * f' v :=
  (((tm g w w' f f').2.2.1 h).2.2.1 h').2
theorem const (z : ℂ) : aux_sym_2464 (fun _ : complexDef_360 g => ‖z‖) fun _ => z := (tm g 0 0 0 0).1 z
omit tm in
theorem aux_sym_191 (h : aux_sym_2464 w f) : aux_sym_2464 w fun v => -f v := fun v aux_sym_6589 =>
  ⟨(h v aux_sym_6589).1.neg, (norm_neg _).trans_le (h v aux_sym_6589).2.1, fun Δ => by simpa [fderiv_fun_neg] using (h v aux_sym_6589).2.2 Δ⟩
theorem aux_sym_39 {ι : Type} (s : Finset ι) {G : ι → complexDef_360 g → ℂ} (h : ∀ i, aux_sym_2464 w (G i)) :
    aux_sym_2464 (fun v => s.card * w v) fun v => ∑ i ∈ s, G i v := by
  induction s using Finset.cons_induction_on with
  | empty => simpa using const (g := g) tm 0
  | cons i s hi ih => exact congr tm (mono tm (add tm (h i) ih) fun v _ => by
      rw [Finset.card_cons]; push_cast; linarith) fun v _ => by rw [Finset.sum_cons]

theorem aux_sym_9930.aux_sym_302 {κ : ℝ} (hκ : κ ≤ aux_sym_6 g) (h : ∀ i j, aux_sym_2464 (fun v => κ * ((aux_sym_6 g : ℝ) ^ n * ((aux_sym_6666 v i i ^ 2) ^ a *
    (aux_sym_6666 v j j ^ 2) ^ b))) fun v => F v i j) (l : n + 1 ≤ n' := by norm_num) : aux_sym_9930 n' a b F := fun i j =>
  mono tm (h i j) fun v _ => by
    have := (aux_le_lem_5009 g).2
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (zpow_le_zpow_right₀ (by linarith) l)) (by positivity)
    rw [zpow_add_one₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hκ (by positivity)
theorem aux_sym_9930.le (h : aux_sym_9930 n a b F) (l : n + 1 ≤ n' := by norm_num) : aux_sym_9930 n' a b F :=
  .aux_sym_302 tm (κ := 1) (by linarith [(aux_le_lem_5009 g).2]) (fun i j => by simpa only [one_mul] using h i j) l
theorem aux_sym_9930.add (h : aux_sym_9930 n a b F) (h' : aux_sym_9930 n a b F') (l : n + 1 ≤ n' := by norm_num) : aux_sym_9930 n' a b fun v => F v + F' v :=
  .aux_sym_302 tm (κ := 2) (by linarith [(aux_le_lem_5009 g).2]) (fun i j => mono tm (AuxNs119.add tm (h i j) (h' i j)) fun _ _ =>
    (two_mul _).ge) l
theorem aux_sym_9930.aux_sym_60 (h : aux_sym_9930 n a b F) (h' : aux_sym_9930 n a b F') (l : n + 1 ≤ n' := by norm_num) : aux_sym_9930 n' a b fun v => F v - F' v := by
  simpa only [sub_eq_add_neg] using h.add tm (F' := fun v => -F' v) (fun i j => aux_sym_191 (h' i j)) l
theorem aux_sym_9930.mul {b' m : ℤ} (h : aux_sym_9930 n a b F) (h' : aux_sym_9930 n' b' c F') (l : n + n' + 1 ≤ m := by norm_num)
    (e : b + b' = 0 := by norm_num) : aux_sym_9930 m a c fun v => F v * F' v :=
  .aux_sym_302 tm (aux_le_lem_5009 g).1 (fun i j => mono tm (aux_sym_39 tm Finset.univ fun k => mono tm (AuxNs119.mul tm (h i k) (h' k j))
    (w' := fun v => 2 * ((aux_sym_6 g : ℝ) ^ (n + n') * ((aux_sym_6666 v i i ^ 2) ^ a * (aux_sym_6666 v j j ^ 2) ^ c))) fun v aux_sym_6589 => by
      have := (aux_le_lem_5009 g).2
      rw [mul_mul_mul_comm, ← zpow_add₀ (by positivity), mul_assoc, ← mul_assoc (_ ^ b),
        ← zpow_add₀ (pow_pos (aux_le_lem_5359 aux_sym_6589 k).1 2).ne', e, zpow_zero, one_mul]) fun v _ => by
      rw [Finset.card_fin, ← mul_assoc, mul_comm _ (2 : ℝ)]) l
theorem aux_sym_9930.up (h : aux_sym_9930 n a b F) : aux_sym_9930 (n + 2) a (b + 1) F := fun i j => mono tm (h i j) fun v aux_sym_6589 => by
  have := (aux_le_lem_5009 g).2
  rw [zpow_add₀ (by positivity), zpow_add_one₀ (pow_pos (aux_le_lem_5359 aux_sym_6589 j).1 2).ne', ← mul_assoc (_ ^ a), mul_mul_mul_comm]
  exact le_mul_of_one_le_right (by positivity) (aux_le_lem_5359 aux_sym_6589 j).2
theorem aux_sym_9930.up' (h : aux_sym_9930 n a b F) : aux_sym_9930 (n + 2) (a + 1) b F := (h.T.up tm).T

end AuxNs119
end aux_sym_3620.P
