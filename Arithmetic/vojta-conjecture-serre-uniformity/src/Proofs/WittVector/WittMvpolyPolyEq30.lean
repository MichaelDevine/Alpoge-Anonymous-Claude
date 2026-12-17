import Proofs.WittVector.WittMvpolyPoly53
import Proofs.WittVector.WittMvpolyPolyEq6

noncomputable section
namespace aux_sym_5167.AuxNs4750
open Polynomial aux_sym_4249.AuxNs4096.aux_sym_9450
open D (aux_sym_1455 aux_sym_10939 aux_decl_560 aux_decl_983 aux_sym_1184 mvpolyAlgHomDef_21 wittCoeffDef_4 auxDef_9292)

namespace AuxNs2275

section aux_decl_826
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem coeff_eq_of_witt_lem_16 (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K) (i : ℕ) :
    mvpolyAlgHomDef_21 K (aux_sym_10461 p K a N G i) = (wittMvpolyPrimeDef_32 p K a N G m0 0).coeff i := by
  have h : mvpolyAlgHomDef_21 K (aux_sym_10461 p K a N G i) = (WittVector.map (mvpolyAlgHomDef_21 K).toRingHom
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_10939 p K) (mvpolyPolySumDef_9 a N G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  have hu : WittVector.map (mvpolyAlgHomDef_21 K).toRingHom ∘ aux_sym_10939 p K = aux_sym_3790 p aux_decl_560 K ∘ auxDef_9292 :=
    funext fun j => D.witt_eq_lem_30 j
  rw [h, MvPolynomial.eval₂_comp_left, D.witt_mvpoly_lem_4, hu, wittMvpolyPrimeDef_32, ← MvPolynomial.eval₂_rename]
  rfl

theorem mvpoly_coeff_eq_of_witt_lem_3 (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K) :
    (wittMvpolyPrimeDef_32 p K a N G m0 1).coeff 0 = MvPolynomial.C (aux_decl_983 m0) -
      (MvPolynomial.X (aux_sym_1184 3 0) * MvPolynomial.X (aux_sym_1184 0 0) + MvPolynomial.X (aux_sym_1184 4 0) * MvPolynomial.X (aux_sym_1184 2 0)) := by
  have hc : ∀ x : WittVector p (AuxStruct4 K aux_decl_560), x.coeff 0 = WittVector.constantCoeff x := fun _ => rfl
  have hr : aux_sym_7793 a N G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [wittMvpolyPrimeDef_32, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

theorem mvpoly_eval_eq_zero_of_witt_lem_2 (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (aux_sym_7793 a N G m0 0) = 0) (i : ℕ) (hi : i < 2) :
    MvPolynomial.eval (wittCoeffDef_4 ζ) (aux_sym_10461 p K a N G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (wittCoeffDef_4 ζ))).comp (WittVector.map (MvPolynomial.C : K →+* aux_sym_1455 K)) =
      RingHom.id (WittVector p K) := by
    refine RingHom.ext fun x => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (wittCoeffDef_4 ζ) (aux_sym_10461 p K a N G i) = (MvPolynomial.eval
      (fun j => WittVector.map (MvPolynomial.eval (wittCoeffDef_4 ζ)) (aux_sym_10939 p K j)) (mvpolyPolySumDef_9 a N G)).coeff i := by
    rw [aux_sym_10461, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ auxDef_9292) (mvpolyPolySumDef_9 a N G) = 0 := by
    rw [← MvPolynomial.eval_rename]
    exact hζ
  have aux_sym_7858 := D.witt_mvpoly_lem_14 2 (mvpolyPolySumDef_9 a N G)
    (fun j => WittVector.map (MvPolynomial.eval (wittCoeffDef_4 ζ)) (aux_sym_10939 p K j)) (ζ ∘ auxDef_9292) fun j => by
      refine TruncatedWittVector.ext fun k => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [D.aux_sym_10939, wittCoeffDef_4]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, aux_sym_7858, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _
end aux_decl_826

theorem mem_of_prime_lem_35 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ω : Fin 5 → ℝ) (w : Fin 3 × Fin 2 → ℕ) (c : ℝ)
    (hω : ∀ v : Fin 3 × Fin 2, ω (auxDef_9292 v.1) * aux_sym_3308 p (aux_sym_1184 (auxDef_9292 v.1) v.2) ≤ (w v : ℝ) / c)
    {e : ℕ} {P : aux_sym_1455 K} (hP : P.IsWeightedHomogeneous w e) :
    mvpolyAlgHomDef_21 K P ∈ submoduleDef_45 p aux_decl_560 K ω ((e : ℝ) / c) := by
  rw [submoduleDef_45, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hm' : (MvPolynomial.rename (fun v : Fin 3 × Fin 2 => aux_sym_1184 (auxDef_9292 v.1) v.2) P).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hm'
  rw [Set.mem_ofPred_eq, aux_sym_377, D.aux_eq_lem_8657, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul, nsmul_eq_mul,
    Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

theorem aux_eq_lem_14389 (a N p : ℕ) (hp : (p : ℝ) ≠ 0) (hN : (N : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    wt a N (auxDef_9292 v.1) * aux_sym_3308 p (aux_sym_1184 (auxDef_9292 v.1) v.2) = (aux_sym_5807 (auxDef_11965 a N) p v : ℝ) / (p * (2 * N)) := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;> simp [wt, auxDef_11965, aux_sym_5807, auxDef_9292, aux_sym_1184, aux_sym_3308] <;> (try field_simp) <;> (try ring_nf) <;> (try simp)

theorem aux_le_lem_4829 (a N p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a) (hN : 1 ≤ N) (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (auxDef_9292 v.1) * aux_sym_3308 p (aux_sym_1184 (auxDef_9292 v.1) v.2) ≤ (aux_sym_5807 (auxDef_11965 a N) p v : ℝ) / p := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < p := lt_of_le_of_ne (Nat.cast_nonneg p) (Ne.symm hp)
  have h0 : ∀ l, aux_sym_3308 p (aux_sym_1184 l 0) = 1 / p := fun l => by
    simp only [aux_sym_3308, aux_sym_1184, D.aux_decl_560, Fin.val_zero, zero_add, pow_one]; field_simp
  have h1 : ∀ l, aux_sym_3308 p (aux_sym_1184 l 1) = 1 := fun l => by
    simp only [aux_sym_3308, aux_sym_1184, D.aux_decl_560, Fin.val_one]; field_simp
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;> simp [auxDef_11965, aux_sym_5807, auxDef_9292, h0, h1] <;>
    first | done | (rw [div_le_div_iff_of_pos_right hpos]; nlinarith) | nlinarith |
      (rw [le_div_iff₀ hpos]; nlinarith) | (rw [h_step_29136 hpos]; nlinarith) |
      (field_simp; nlinarith)

end AuxNs2275

open AuxNs2275 in
theorem AuxNs1418 : AuxNs2275 := by
  intro p _ K _ a N G m0 ζ
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨fun i _ => coeff_eq_of_witt_lem_16 a N G m0 i, mvpoly_coeff_eq_of_witt_lem_3 a N G m0, D.mvpoly_eval_eq_of_witt_lem_2 ζ,
    fun h i hi => mvpoly_eval_eq_zero_of_witt_lem_2 a N G m0 ζ h i hi, fun ha hN e P hP => ⟨?_, ?_⟩, D.mvpoly_eq_of_prime_lem_2⟩
  · have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    exact mem_of_prime_lem_35 _ _ _ (fun      v => (aux_eq_lem_14389 a N p hp hN' v).le) hP
  · exact mem_of_prime_lem_35 _ _ _ (aux_le_lem_4829 a N p hp ha hN) hP

end aux_sym_5167.AuxNs4750
