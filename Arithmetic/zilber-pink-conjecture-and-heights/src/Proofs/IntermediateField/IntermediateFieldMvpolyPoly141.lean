import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly151
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEqZero11

set_option autoImplicit false
namespace aux_sym_4729.AuxNs2420.AuxStruct4
open Polynomial aux_sym_9078.aux_sym_3096 aux_sym_6671.H.IntermediateFieldMvpolyNs9

def auxDef_2440 : ℕ → ℕ
  | 0 => 1
  | n + 1 => 7 * auxDef_2440 n + 2

theorem aux_lem_20042 : ∀ n, mvpolyComplexCardDef n (auxDef_2440 n)
  | 0 => aux_sym_6671.H.IntermediateFieldMvpolyNs9.aux_sym_363
  | n + 1 => aux_sym_6671.H.IntermediateFieldMvpolyNs9.aux_sym_302 (aux_lem_20042 n)

theorem aux_le_lem_9518 (n : ℕ) : auxDef_2440 n + 1 ≤ 2 * 7 ^ n := by
  induction n with
  | zero => simp [auxDef_2440]
  | succ n ih => rw [auxDef_2440, pow_succ]; omega

theorem aux_le_lem_10207 {n R : ℕ} (hR : 65536 ≤ R) (hn : n ≤ R) : 5 * auxDef_2440 n ≤ aux_sym_3620.E 2 R := by
  have a1 := aux_le_lem_9518 n
  have a2 : 7 ^ n ≤ 16 ^ n := Nat.pow_le_pow_left (by norm_num) n
  have a3 : 5 * auxDef_2440 n ≤ 2 ^ (4 * (n + 1)) := by
    rw [pow_mul, show (2 : ℕ) ^ 4 = 16 by norm_num, pow_succ]
    omega
  have aux_sym_6438 : 4 * (n + 1) ≤ 2 ^ R := by
    have := aux_sym_3620.aux_le_lem_4 (x := R) hR
    nlinarith
  have aux_sym_6135 : 2 ^ 2 ^ R ≤ aux_sym_3620.E 2 R := by
    refine le_trans ?_ (aux_sym_3620.aux_le_lem_9176 (show 1 ≤ 2 by norm_num) R)
    change 2 ^ 2 ^ R ≤ aux_sym_3620.E (0 + 1) R
    rw [aux_sym_3620.aux_eq_lem_13095, aux_sym_3620.aux_eq_lem_6207]
    refine le_trans ?_ (aux_sym_3620.aux_le_lem_2757 (show 2 ≤ R by omega) R)
    exact le_of_eq rfl
  exact a3.trans ((Nat.pow_le_pow_right two_pos aux_sym_6438).trans aux_sym_6135)

theorem ring_hom_complex_ne_zero_lem {n c : ℕ} (h : mvpolyComplexCardDef n c) : ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin n → L) (κ : Type) [Fintype κ]
    (x : κ → L) (Y : ℕ), IsTranscendenceBasis ℚ T → 2 ≤ Y → Fintype.card κ ≤ Y → (∀ i, aux_sym_9078.aux_sym_3096.aux_sym_4240 T (x i) Y (2 ^ Y)) →
    Module.finrank (aux_sym_9078.aux_sym_3096.AuxNs187 T) (IntermediateField.adjoin (aux_sym_9078.aux_sym_3096.AuxNs187 T) (Set.range x)) ≤ Y → (∀ φ : aux_sym_9078.aux_sym_3096.aux_sym_4464 T →+* ℂ, ∃ i, aux_sym_9078.aux_sym_3096.val φ (x i) ≠ 0) →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ (5 * c) ∧ ∀ 𝔪 : Ideal (aux_sym_9078.aux_sym_3096.aux_decl_700 T), 𝔪.IsPrime → (∀ i h, ⟨x i, h⟩ ∈ 𝔪) → (N : aux_sym_9078.aux_sym_3096.aux_decl_700 T) ∈ 𝔪 :=
  fun L _ _ _ T κ _ x Y hT hY hκ h1 h2 h3 => by
  classical
  haveI : Algebra.IsAlgebraic (aux_sym_9078.aux_sym_3096.AuxNs187 T) L := hT.isAlgebraic_field
  let E := IntermediateField.adjoin (aux_sym_9078.aux_sym_3096.AuxNs187 T) (Set.range x)
  haveI : FiniteDimensional (aux_sym_9078.aux_sym_3096.AuxNs187 T) E := IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  have h_step_15380 : ∀ i, x i ∈ E := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let w := fun i => (Fintype.equivFin κ i : ℕ)
  have aux_sym_3055 : ∀ i, w i ≤ Y := fun i => (Fintype.equivFin κ i).2.le.trans hκ
  let y := fun a : Fin (Y * Y + 1) => ∑ i, (((a : ℕ) ^ w i : ℕ) : L) * x i
  have aux_sym_2778 : ∀ a, aux_sym_9078.aux_sym_3096.aux_sym_4240 T (y a) Y ((2 ^ Y) ^ (2 * Y + 2)) := fun a => (aux_sym_9078.aux_sym_3096.aux_sym_4240.aux_sym_39 _ fun i _ => ((aux_sym_9078.aux_sym_3096.aux_sym_4240.natCast _).mul (h1 i)).mono (zero_add _).le
    (mul_le_mul_of_nonneg_right (by simpa using (aux_sym_6537 hY a (aux_sym_3055 i) hκ).1) (by positivity))).mono le_rfl (aux_sym_6537 hY a le_rfl hκ).2
  have y2 : ∀ a, aux_sym_377 T (y a) ≤ Y := fun a => by
    haveI : Module.Free (aux_sym_9078.aux_sym_3096.AuxNs187 T) E := Module.Free.of_divisionRing _ _
    have : y a ∈ E := sum_mem fun i _ => mul_mem (natCast_mem _ _) (h_step_15380 i)
    exact ((congrArg natDegree (IntermediateField.minpoly_eq (⟨y a, this⟩ : E))).ge.trans (minpoly.natDegree_le _)).trans h2
  have h_step_28263 : ∀ (F : Type) [Field F] (A : Subring L) (φ : A →+* F) (v : κ → L), (∀ i, v i ∈ A) → ∀ a : ℕ,
      aux_sym_9078.aux_sym_3096.val φ (∑ i, ((a ^ w i : ℕ) : L) * v i) = ∑ i, (a : F) ^ w i * aux_sym_9078.aux_sym_3096.val φ (v i) := fun F _ A φ v aux_sym_6589 a => by
    rw [sum_lem_4 φ _ fun i _ => mul_mem (natCast_mem _ _) (aux_sym_6589 i)]
    exact Finset.sum_congr rfl fun i _ => by rw [aux_lem_585 φ (natCast_mem _ _) (aux_sym_6589 i), aux_eq_lem_4, Nat.cast_pow]
  choose p p1 p2 aux_sym_838 aux_sym_2364 using fun a => AuxNs366.aux_lem_226 _ L T hT (y a) (aux_sym_2778 a).1
  have c1 : Y * Y + 1 ≤ Y ^ 5 ∧ (Y * (2 * Y + 2) + 1) * Y ≤ Y ^ 5 := by
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' hY
    ring_nf
    omega
  have c2 : ∀ a, aux_sym_4958 ((p a).coeff 0) (Y ^ 5) (2 ^ Y ^ 5) := fun a => (aux_sym_2364 a _ _ (one_le_pow₀ (one_le_pow₀ one_le_two)) (aux_sym_2778 a) 0).mono
    ((Nat.mul_le_mul_right Y (y2 a)).trans (Nat.le_of_succ_le c1.1)) (by
      rw [← pow_mul, ← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul_left _ (y2 a)).trans c1.2))
  have aux_sym_10146 : ∀ t : Fin n → ℂ, ∃ a, MvPolynomial.aeval t ((p a).coeff 0) ≠ 0 := fun t => by
    obtain ⟨φ, hφ⟩ := (AuxNs4558.aux_sym_284 _ L T hT ℂ).1 t
    obtain ⟨a, ha⟩ := aux_sym_7090 (Fin.val_injective.comp (Fintype.equivFin κ).injective) aux_sym_3055
      (Finset.univ.image fun (ι : E →ₐ[aux_sym_9078.aux_sym_3096.AuxNs187 T] L) i => aux_sym_9078.aux_sym_3096.val φ (ι ⟨x i, h_step_15380 i⟩))
      (Finset.card_image_le.trans ((AlgHom.card (aux_sym_9078.aux_sym_3096.AuxNs187 T) E L).trans_le h2))
    refine ⟨a, fun e => ?_⟩
    obtain ⟨r, -, r1, r2⟩ := (AuxNs4558.aux_sym_284 _ L T hT ℂ).2 φ ((p a).map (aux_sym_1037 T)) 0 ((p1 a).map _)
      (fun k => by rw [coeff_map]; exact aux_sym_8037 _ (aux_sym_1568 T) _) (by
        rw [Finset.sum_range_succ', coeff_map, show aux_sym_9078.aux_sym_3096.val φ (aux_sym_1037 T _) = _ from aux_sym_10227 φ (aux_sym_1568 T) _, funext hφ, e]
        simp)
    obtain ⟨s, -, s1, s2⟩ := poly_alg_hom_eq_lem_16 (K := aux_sym_9078.aux_sym_3096.AuxNs187 T) (y a)
    rw [aux_sym_838, s1] at r1
    obtain ⟨g, rfl⟩ := s2 r (roots_multiset_prod_X_sub_C s ▸ (mem_roots (monic_multiset_prod_of_monic _ _
      fun _ _ => monic_X_sub_C _).ne_zero).2 r1)
    have g1 := fun b (hb : b ∈ aux_sym_9078.aux_sym_3096.aux_sym_4464 T) => mem_of_ring_hom_lem_7 (g : L →+* L) (eq_of_alg_hom_lem_170 g) hb
    obtain ⟨i, hi⟩ := h3 (φ.comp ((g : L →+* L).restrict _ _ g1))
    refine hi (((aux_lem_9595 _ (h1 i).aux_sym_6480).trans (aux_lem_9595 φ (g1 _ (h1 i).aux_sym_6480)).symm).trans
      (congrFun (ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ (g.toAlgHom.comp E.val))) ?_) i))
    simp only [y, map_sum, map_mul, map_natCast] at r2
    exact (h_step_28263 ℂ _ φ _ (fun i => g1 _ (h1 i).aux_sym_6480) a).symm.trans r2
  obtain ⟨N, n1, aux_sym_6544, aux_sym_1186⟩ := h _ _ (Y ^ 5) (hY.trans (Nat.le_self_pow (by norm_num) Y)) ((Fintype.card_fin _).trans_le c1.1) c2 aux_sym_10146
  refine ⟨N, n1, pow_mul Y 5 c ▸ aux_sym_6544, fun 𝔪 h_step_53203 hx => ?_⟩
  let ψ := (algebraMap _ (FractionRing (aux_sym_9078.aux_sym_3096.aux_decl_700 T ⧸ 𝔪))).comp (Ideal.Quotient.mk 𝔪)
  have aux_sym_11010 : ∀ b, ψ b = 0 ↔ b ∈ 𝔪 := fun b => (map_eq_zero_iff _ (IsFractionRing.injective (aux_sym_9078.aux_sym_3096.aux_decl_700 T ⧸ 𝔪) _)).trans
    Ideal.Quotient.eq_zero_iff_mem
  refine (aux_sym_11010 _).1 ((map_natCast ψ N).trans (aux_sym_1186 _ (fun i => aux_sym_9078.aux_sym_3096.val ψ (T i)) fun a => ?_))
  have e1 : (p a).eval₂ (aux_sym_1037 T) (y a) = 0 := by rw [← eval_map, aux_sym_838, eval_map_algebraMap, minpoly.aeval]
  have e2 : ∀ k, aux_sym_1037 T ((p a).coeff k) ∈ aux_sym_9078.aux_sym_3096.aux_decl_700 T := fun k => aux_sym_8037 _ (aux_mem_lem_689 T) _
  have aux_sym_7858 : aux_sym_9078.aux_sym_3096.val ψ (y a) = 0 := (h_step_28263 _ _ ψ x (fun i => (h1 i).1) a).trans (Finset.sum_eq_zero fun i _ => by
    rw [aux_lem_9595 ψ (h1 i).1, (aux_sym_11010 _).2 (hx i _), mul_zero])
  have aux_sym_755 := congrArg (aux_sym_9078.aux_sym_3096.val ψ) e1
  rw [eval₂_eq_sum_range, sum_lem_4 ψ _ fun k _ => mul_mem (e2 k) (pow_mem (aux_sym_2778 a).1 k), Finset.sum_range_succ'] at aux_sym_755
  simp only [aux_lem_585 ψ (e2 _) (pow_mem (aux_sym_2778 a).1 _), aux_lem_531 ψ (aux_sym_2778 a).1, aux_sym_7858] at aux_sym_755
  rw [← aux_sym_10227 ψ (aux_mem_lem_689 T)]
  simpa using aux_sym_755

theorem aux_lem_6281 : auxDef_6409 := fun n R hR hn L _ _ _ T κ _ x Y hT hY hκ h1 h2 h3 => by
  obtain ⟨N, n1, aux_sym_6544, aux_sym_1186⟩ := ring_hom_complex_ne_zero_lem (aux_lem_20042 n) L T κ x Y hT hY hκ h1 h2 h3
  exact ⟨N, n1, aux_sym_6544.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) (aux_le_lem_10207 hR hn))), aux_sym_1186⟩

end aux_sym_4729.AuxNs2420.AuxStruct4
