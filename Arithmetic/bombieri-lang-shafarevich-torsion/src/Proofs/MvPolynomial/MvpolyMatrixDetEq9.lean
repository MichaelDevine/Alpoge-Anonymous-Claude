import Proofs.MvPolynomial.MvpolyDetCard

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V AuxNs3991

namespace AuxNs3736

variable {s r : ℕ} {φ : Type} [Fintype φ] [DecidableEq φ]

theorem prod_eq_lem_85 {α : Type} [CommMonoid α] (F : auxDef_14162 s r φ → α) (a : auxDef_14162 s r φ)
    (n : ℕ) : ∏ x, F x ^ aux_sym_227 a n x = F a ^ n := by
  simp [aux_sym_227, pow_ite]

theorem prod_eq_lem_106 {α : Type} [CommMonoid α] (P : aux_sym_3711 s r φ) (j : Fin (s + 1)) (f : φ)
    (F : auxDef_14162 s r φ → α) :
    ∏ x, F x ^ sumDef_190 P j f x = F (auxDef_10874 (P.shape f).real) * ∏ i, F (auxDef_11704 j f i) := by
  simp only [sumDef_190, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum, prod_eq_lem_85]
  rw [Finset.prod_comm]
  simp only [prod_eq_lem_85, pow_one]

omit [Fintype φ] in
theorem aux_le_lem_406 (P : aux_sym_3711 s r φ) (j : Fin (s + 1)) (f : φ) (x : auxDef_14162 s r φ) :
    sumDef_190 P j f x ≤ 1 + (s + r) := by
  have h1 : ∀ a : auxDef_14162 s r φ, aux_sym_227 a 1 x ≤ 1 := fun a => by
    unfold aux_sym_227; split_ifs <;> simp
  simp only [sumDef_190, Pi.add_apply, Finset.sum_apply]
  calc _ ≤ 1 + ∑ _i : Fin (s + r), 1 := add_le_add (h1 _) (Finset.sum_le_sum fun i _ => h1 _)
    _ = 1 + (s + r) := by simp

end AuxNs3736

open AuxNs3736 in
theorem aux_lem_24172 : AuxNs3736 := by
  intro h_step_14418 h_step_34781 s r D W T θ e t g φ _ _ P 𝓛 h_step_10179 R _ c x E hden
  dsimp only
  intro f j
  refine ⟨fun hk i => ?_, fun q hq => ?_, fun l k => ?_⟩
  · have hk' : (P.shape f).kind ≠ 1 := hk
    show E * aux_sym_636 c x (aux_decl_9 P 𝓛 g 0 (aux_sym_931 P j f i)) = 0
    simp [aux_decl_9, aux_sym_931, hk']
  · show aux_sym_636 c x (aux_sym_10066 j f q) = 0
    simp [aux_sym_10066, not_le.mpr hq]
  set F : auxDef_14162 s r φ → R := fun i => aux_sym_636 c x (auxDef_3914 P 𝓛 i)
  have hE : E * ∏ i, F i ^ aux_sym_203 g = 1 := by
    rw [← hden, mul_comm]
    simp [aux_decl_360, F, map_prod, map_pow]
  have hsr : s + r ≤ g := by obtain ⟨-, -, h⟩ := h_step_10179; omega
  have hk : ∀ i, sumDef_190 P j f i ≤ aux_sym_203 g := fun i =>
    (aux_le_lem_406 P j f i).trans (by unfold aux_sym_203; nlinarith)
  have hfr : ∀ (k : auxDef_14162 s r φ → ℕ) a,
      aux_sym_636 c x (aux_decl_9 P 𝓛 g k a) = aux_sym_636 c x a * ∏ i, F i ^ (aux_sym_203 g - k i) := by
    intro k a
    simp only [aux_decl_9, map_mul, map_prod, map_pow, F]
  set B : Matrix (Fin (s + r)) (Fin (s + r)) R := (matrixDef_215 𝓛 j f).map (aux_sym_636 c x)
  set M := (matrixDef_128 P 𝓛 j f).map (aux_sym_636 c x)
  have aux_sym_6395 : B.det = ∏ i, B i i := Matrix.det_of_isUpperTriangular fun i k hki => by
    show aux_sym_636 c x (aux_sym_10066 j f (i, k)) = 0
    have hki' : ¬ i ≤ k := not_le.mpr hki
    simp [aux_sym_10066, hki']
  have h_step_33510 : ∏ i, F i ^ sumDef_190 P j f i = aux_sym_636 c x (aux_sym_4795 (P.shape f).real) * B.det := by
    rw [prod_eq_lem_106, aux_sym_6395]; rfl
  set w := E * ∏ i, F i ^ (aux_sym_203 g - sumDef_190 P j f i) with hw
  have hwu : w * (aux_sym_636 c x (aux_sym_4795 (P.shape f).real) * B.det) = 1 := by
    have := h_step_14418 R (auxDef_14162 s r φ) F (aux_sym_203 g) (sumDef_190 P j f) E 1 hk hE
    rwa [one_mul, h_step_33510] at this
  have h_step_5088 : (matrixDef_128 P 𝓛 j f * (matrixDef_215 𝓛 j f).adjugate).map (aux_sym_636 c x) =
      M * B.adjugate := by
    rw [Matrix.map_mul]
    congr 1
    exact RingHom.map_adjugate (aux_sym_636 c x) _
  have hcol : ∀ i, aux_sym_636 c x (matrixProdDef_4 P 𝓛 j f l i) =
      (M * B.adjugate) l i - ((P.shape f).e l : R) * aux_sym_636 c x (aux_sym_931 P j f i) * B.det := by
    intro i
    rw [matrixProdDef_4, map_sub, map_mul, map_mul, map_intCast, map_prod, aux_sym_6395, ← h_step_5088]
    rfl
  have hY : ∀ i, E * aux_sym_636 c x (aux_decl_9 P 𝓛 g (sumDef_190 P j f) (matrixProdDef_4 P 𝓛 j f l i)) =
      w * aux_sym_636 c x (matrixProdDef_4 P 𝓛 j f l i) := by
    intro i; rw [hfr, hw]; ring
  have h_step_3470 : ∀ i, E * aux_sym_636 c x (aux_decl_9 P 𝓛 g 0 (aux_sym_931 P j f i)) =
      aux_sym_636 c x (aux_sym_931 P j f i) := by
    intro i
    have := h_step_14418 R (auxDef_14162 s r φ) F (aux_sym_203 g) 0 E (aux_sym_636 c x (aux_sym_931 P j f i))
      (fun _ => Nat.zero_le _) hE
    simpa [hfr] using this
  have h_step_45139 : M l k = aux_sym_636 c x (aux_sym_4795 (P.shape f).real) * aux_sym_636 c x (size (P.shape f).real) ^
      P.σ j k * P.aux_sym_288 (auxDef_7563 P 𝓛 D W T e t g c x E) j l k := by
    show aux_sym_636 c x (matrixDef_128 P 𝓛 j f l k) = _
    simp only [matrixDef_128, map_mul, map_pow]
    rw [(h_step_34781 s r φ 𝓛.γ R P c x (auxDef_7563 P 𝓛 D W T e t g c x E) fun _ _ => rfl).1]
  show aux_sym_636 c x (aux_sym_4795 (P.shape f).real) * aux_sym_636 c x (size (P.shape f).real) ^ P.σ j k *
      P.aux_sym_288 (auxDef_7563 P 𝓛 D W T e t g c x E) j l k =
    ∑ i, (aux_sym_636 c x (aux_sym_4795 (P.shape f).real) *
      (E * aux_sym_636 c x (aux_decl_9 P 𝓛 g (sumDef_190 P j f) (matrixProdDef_4 P 𝓛 j f l i))) +
      ((P.shape f).e l : R) * (E * aux_sym_636 c x (aux_decl_9 P 𝓛 g 0 (aux_sym_931 P j f i)))) * B i k
  simp only [hY, h_step_3470, hcol, ← h_step_45139]
  have key : ∀ i, (aux_sym_636 c x (aux_sym_4795 (P.shape f).real) * (w * ((M * B.adjugate) l i -
      ((P.shape f).e l : R) * aux_sym_636 c x (aux_sym_931 P j f i) * B.det)) +
      ((P.shape f).e l : R) * aux_sym_636 c x (aux_sym_931 P j f i)) * B i k =
      aux_sym_636 c x (aux_sym_4795 (P.shape f).real) * w * ((M * B.adjugate) l i * B i k) := fun i => by
    linear_combination (-(((P.shape f).e l : R) * aux_sym_636 c x (aux_sym_931 P j f i) * B i k)) * hwu
  rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, ← Matrix.mul_apply,
    Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
    smul_eq_mul]
  linear_combination (-(M l k)) * hwu

end aux_sym_5167.AuxNs1036
