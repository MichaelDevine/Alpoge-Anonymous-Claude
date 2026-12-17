import Proofs.MvPolynomial.MvpolyDetCard

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

namespace AuxNs3847
variable {s r : ℕ} {φ γ F : Type}

theorem aux_lem_23100 [CommRing F] (c : γ → F) (z : AuxNs117 s r φ F) (j : Fin (s + 1)) (f : φ)
    (i k : Fin (s + r)) :
    aux_sym_636 c (auxDef_6660 z) (aux_sym_10066 j f (i, k)) = if i ≤ k then z.b j f (i, k) else 0 := by
  unfold aux_sym_10066
  split_ifs <;> simp [aux_sym_636, auxDef_6660]

theorem aux_eq_lem_9436 [CommRing F] (c : γ → F) (z : AuxNs117 s r φ F) (a : Bool) :
    aux_sym_636 c (auxDef_6660 z) (aux_sym_4795 a) = z.u a := by
  simp [aux_sym_4795, aux_sym_636, auxDef_6660]

theorem aux_eq_lem_11343 [CommRing F] (c : γ → F) (z : AuxNs117 s r φ F) (aux_sym_6589 : z.v false = 1) (a : Bool) :
    aux_sym_636 c (auxDef_6660 z) (size a) = z.v a := by
  cases a <;> simp [size, aux_sym_636, auxDef_6660, aux_sym_6589]

theorem aux_eq_lem_7706 [CommRing F] (c : γ → F) (P : aux_sym_3711 s r φ) (z : AuxNs117 s r φ F)
    (j : Fin (s + 1)) (f : φ) (i : Fin (s + r))
    (h : (P.shape f).kind ≠ 1 → z.y j f (none, i) = 0) :
    aux_sym_636 c (auxDef_6660 z) (aux_sym_931 P j f i) = z.y j f (none, i) := by
  unfold aux_sym_931
  split_ifs with hk
  · simp [aux_sym_636, auxDef_6660]
  · simp [h hk]

variable [DecidableEq φ]

theorem prod_eq_lem_85 [Fintype φ] {R : Type} [CommMonoid R] (E : auxDef_14162 s r φ → R)
    (a : auxDef_14162 s r φ) : ∏ i, E i ^ aux_sym_227 a 1 i = E a := by
  simp [aux_sym_227, pow_ite]

theorem prod_eq_lem_106 [Fintype φ] {R : Type} [CommMonoid R] (P : aux_sym_3711 s r φ)
    (E : auxDef_14162 s r φ → R) (j : Fin (s + 1)) (f : φ) :
    ∏ i, E i ^ sumDef_190 P j f i = E (auxDef_10874 (P.shape f).real) * ∏ k, E (auxDef_11704 j f k) := by
  simp only [sumDef_190, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum]
  rw [prod_eq_lem_85, Finset.prod_comm]
  simp only [prod_eq_lem_85]

theorem aux_le_lem_406 [Fintype φ] (P : aux_sym_3711 s r φ) (j : Fin (s + 1)) (f : φ) (i : auxDef_14162 s r φ) :
    sumDef_190 P j f i ≤ 1 + (s + r) := by
  have h1 : ∀ a b : auxDef_14162 s r φ, aux_sym_227 a 1 b ≤ 1 := fun a b => by
    unfold aux_sym_227; split_ifs <;> omega
  calc sumDef_190 P j f i
      = aux_sym_227 (auxDef_10874 (P.shape f).real) 1 i + ∑ k, aux_sym_227 (auxDef_11704 j f k) 1 i := by
        simp [sumDef_190, Finset.sum_apply]
    _ ≤ 1 + ∑ _k : Fin (s + r), 1 := add_le_add (h1 _ _) (Finset.sum_le_sum fun k _ => h1 _ _)
    _ = 1 + (s + r) := by simp

end AuxNs3847

open AuxNs3847 in
theorem aux_lem_3524 : AuxNs3847 := by
  intro hF h_step_34781 aux_sym_5952 hD s r D W T θ e t g φ _ _ P 𝓛 hS F _ c z h_step_34073 hU h_step_4656 ev δ j f l i
  have hδ : δ ≠ 0 := hD h_step_34781 aux_sym_5952 s r D W T θ e t g φ P 𝓛 hS F c z hU h_step_4656
  obtain ⟨aux_sym_6589, h_step_17833⟩ := h_step_34073
  obtain ⟨-, -, hj⟩ := h_step_17833 f
  obtain ⟨h_step_3470, h_step_35581, hfr, -⟩ := hj j
  obtain ⟨-, h_step_4437, h_step_7917⟩ := hU
  set κ := P.shape f
  set u := z.u κ.real
  let aux_sym_1872 : Matrix (Fin (s + r)) (Fin (s + r)) F := Matrix.of fun i k => z.b j f (i, k)
  let aux_sym_998 : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
    Matrix.of fun l i => u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)
  have hframe := (h_step_34781 s r φ 𝓛.γ F P c (auxDef_6660 z) z fun l k => by
    simp [aux_sym_7892, aux_sym_636, auxDef_6660]).1 j
  have hM : (matrixDef_128 P 𝓛 j f).map ev = aux_sym_998 * aux_sym_1872 := by
    ext l k
    simp only [Matrix.map_apply, matrixDef_128, map_mul, map_pow, aux_eq_lem_9436, aux_eq_lem_11343 c z aux_sym_6589,
      hframe, Matrix.mul_apply, Matrix.of_apply, aux_sym_998, aux_sym_1872, ev]
    exact hfr l k
  have hB : (matrixDef_215 𝓛 j f).map ev = aux_sym_1872 := by
    ext i k
    simp only [Matrix.map_apply, matrixDef_215, Matrix.of_apply, ev, aux_lem_23100, aux_sym_1872]
    split_ifs with hik
    · rfl
    · exact (h_step_35581 (i, k) (lt_of_not_ge hik)).symm
  have aux_sym_6395 : aux_sym_1872.det = ∏ i, z.b j f (i, i) :=
    Matrix.det_of_isUpperTriangular fun i k hki => h_step_35581 (i, k) hki
  have hadj := RingHom.map_adjugate ev (matrixDef_215 𝓛 j f)
  simp only [RingHom.mapMatrix_apply] at hadj
  have key : (matrixDef_128 P 𝓛 j f * (matrixDef_215 𝓛 j f).adjugate).map ev = aux_sym_1872.det • aux_sym_998 := by
    rw [Matrix.map_mul, hadj, hB, hM, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
      Matrix.mul_one]
  have hnum : ev (matrixProdDef_4 P 𝓛 j f l i) = u * (∏ k, z.b j f (k, k)) * z.y j f (some l, i) := by
    have hli := congrFun (congrFun key l) i
    simp only [Matrix.map_apply] at hli
    simp only [matrixProdDef_4, map_sub, map_mul, map_intCast, map_prod, hli, ev,
      aux_eq_lem_7706 c P z j f i (h_step_3470 · i), aux_lem_23100, le_refl, ite_true]
    simp only [Matrix.smul_apply, aux_sym_998, Matrix.of_apply, aux_sym_6395, smul_eq_mul]
    ring
  have hN : ∀ k, sumDef_190 P j f k ≤ aux_sym_203 g := fun k => by
    have h2 : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
    have := aux_le_lem_406 P j f k
    unfold aux_sym_203
    obtain ⟨-, -, hg⟩ := hS
    omega
  have hinv : δ⁻¹ * ∏ k, ev (auxDef_3914 P 𝓛 k) ^ aux_sym_203 g = 1 := by
    have h_step_17470 : δ = ∏ k, ev (auxDef_3914 P 𝓛 k) ^ aux_sym_203 g := by
      simp only [δ, ev, aux_decl_360, map_prod, map_pow]
    rw [← h_step_17470]
    exact inv_mul_cancel₀ hδ
  have h_step_43002 := hF F _ (fun k => ev (auxDef_3914 P 𝓛 k)) (aux_sym_203 g) (sumDef_190 P j f) δ⁻¹
    (ev (matrixProdDef_4 P 𝓛 j f l i)) hN hinv
  rw [prod_eq_lem_106, hnum] at h_step_43002
  have hdiag : ∀ k, ev (auxDef_3914 P 𝓛 (auxDef_11704 j f k)) = z.b j f (k, k) := fun k => by
    simp [auxDef_3914, auxDef_11704, ev, aux_lem_23100]
  have hunif : ev (auxDef_3914 P 𝓛 (auxDef_10874 (P.shape f).real)) = u := by
    simp [auxDef_3914, auxDef_10874, ev, aux_eq_lem_9436, u, κ]
  simp only [hdiag, hunif] at h_step_43002
  have aux_sym_8036 : u * ∏ k, z.b j f (k, k) ≠ 0 :=
    mul_ne_zero (h_step_4437 _).1 (Finset.prod_ne_zero_iff.2 fun k _ => (h_step_7917 j).2 f k)
  show ev (aux_decl_9 P 𝓛 g (sumDef_190 P j f) (matrixProdDef_4 P 𝓛 j f l i)) / δ = _
  have aux_sym_398 : ev (aux_decl_9 P 𝓛 g (sumDef_190 P j f) (matrixProdDef_4 P 𝓛 j f l i)) =
      ev (matrixProdDef_4 P 𝓛 j f l i) * ∏ k, ev (auxDef_3914 P 𝓛 k) ^ (aux_sym_203 g - sumDef_190 P j f k) := by
    simp [aux_decl_9, ev]
  rw [div_eq_inv_mul, aux_sym_398, hnum]
  apply mul_right_cancel₀ aux_sym_8036
  linear_combination h_step_43002

end aux_sym_5167.AuxNs1036
