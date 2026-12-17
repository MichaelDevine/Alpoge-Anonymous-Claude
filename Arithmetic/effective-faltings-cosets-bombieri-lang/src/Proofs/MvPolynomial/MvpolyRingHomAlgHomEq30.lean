module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace14

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5603
open aux_sym_5167.V MvPolynomial

variable {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F)

theorem aux_sym_6400 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := dif_pos hx

theorem aux_lem_319 : z.val 1 = 1 := by
  rw [aux_sym_6400 z (one_mem _)]
  exact map_one z.φ

theorem aux_sym_290 : z.val 0 = 0 := by
  rw [aux_sym_6400 z (zero_mem _)]
  exact map_zero z.φ

theorem aux_lem_530 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [aux_sym_6400 z hx, aux_sym_6400 z hy, aux_sym_6400 z (add_mem hx hy), ← map_add]
  rfl

theorem aux_lem_585 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [aux_sym_6400 z hx, aux_sym_6400 z hy, aux_sym_6400 z (mul_mem hx hy), ← map_mul]
  rfl

theorem sum_lem_4 {α : Type} (s : Finset α) (f : α → K) (hf : ∀ a ∈ s, f a ∈ z.A) :
    (∑ a ∈ s, f a) ∈ z.A ∧ z.val (∑ a ∈ s, f a) = ∑ a ∈ s, z.val (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨zero_mem _, by simpa using aux_sym_290 z⟩
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem h1 h2, by rw [aux_lem_530 z h1 h2, h3]⟩

theorem aux_lem_14696 {α : Type} (s : Finset α) (f : α → K) (hf : ∀ a ∈ s, f a ∈ z.A) :
    (∏ a ∈ s, f a) ∈ z.A ∧ z.val (∏ a ∈ s, f a) = ∏ a ∈ s, z.val (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨one_mem _, by simpa using aux_lem_319 z⟩
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨mul_mem h1 h2, by rw [aux_lem_585 z h1 h2, h3]⟩

theorem aux_lem_253 {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := fun h =>
  one_ne_zero (by rw [← aux_lem_319 z, ← mul_inv_cancel₀ h0, aux_lem_585 z hx hx', h, zero_mul] : (1 : F) = 0)

theorem aux_lem_517 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (hxy : x / y ∈ z.A) (hy0 : z.val y ≠ 0) :
    z.val (x / y) = z.val x / z.val y := by
  have h_step_2737 : y ≠ 0 := fun h => hy0 (by rw [h, aux_sym_290])
  rw [eq_div_iff hy0, ← aux_lem_585 z hxy hy, div_mul_cancel₀ _ h_step_2737]

variable {k : Type} [Field k] [Algebra k K]

def aux_sym_10811 (hk : ∀ c : k, algebraMap k K c ∈ z.A) : k →+* F :=
  z.φ.comp ((algebraMap k K).codRestrict z.A hk)

theorem alg_hom_eq_lem_300 (hk : ∀ c : k, algebraMap k K c ∈ z.A) (c : k) :
    aux_sym_10811 z hk c = z.val (algebraMap k K c) := (aux_sym_6400 z (hk c)).symm

theorem aux_sym_10227 (hk : ∀ c : k, algebraMap k K c ∈ z.A) {σ : Type} (w : σ → K) (hw : ∀ l, w l ∈ z.A)
    (p : MvPolynomial σ k) :
    aeval w p ∈ z.A ∧ z.val (aeval w p) = eval₂ (aux_sym_10811 z hk) (fun l => z.val (w l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [alg_hom_eq_lem_300] using hk a
  | add p q hp hq =>
    rw [map_add, eval₂_add]
    exact ⟨add_mem hp.1 hq.1, by rw [aux_lem_530 z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p l hp =>
    rw [map_mul, eval₂_mul, aeval_X, eval₂_X]
    exact ⟨mul_mem hp.1 (hw l), by rw [aux_lem_585 z hp.1 (hw l), hp.2]⟩

end AuxNs3019.AuxNs3294.AuxNs5603
