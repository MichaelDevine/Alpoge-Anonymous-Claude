import Proofs.WittVector.WittMatrixZmod5
import Proofs.WittVector.WittMatrixLinIndep

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs3827
variable {p : ℕ} [Fact p.Prime]

theorem aux_lem_6330 [NeZero p] (y : AuxNs265 p) : AuxNs564 (matrixDef_132 y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [matrixDef_132] at this

end AuxNs3827

open AuxNs3827 in
theorem aux_lem_8505 : AuxNs3827 := by
  intro lim aux_sym_6674 levels h_step_22198 p _ _ W _ D S U lam m hU hI ok o ho ξ aux_sym_444 ι aux_sym_10208 c t hξ h_step_26704 h_step_23599 hunif
  by_cases hc : o + 1 ≤ c ∨ t = 0
  · refine aux_sym_6674 p W D S U lam m hU hI ok o ho ξ aux_sym_444 hξ h_step_26704 _ _ hunif (aux_lem_6330 _) fun k => ?_
    cases k
    · exact ⟨1, by simp [matrixDef_132]⟩
    · refine ⟨0, ?_⟩
      simp only [matrixDef_132, Matrix.of_apply, ite_true, Int.cast_zero, sub_zero]
      rcases hc with hc | hc
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hc) _
      · simp [hc]
  push Not at hc
  obtain ⟨hc, ht⟩ := hc
  have aux_sym_8282 : c ≤ o := Nat.lt_succ_iff.1 hc
  set u : (aux_sym_7932 p)ˣ := Units.mk0 t ht
  set X := aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)
  set V := zmodDef_166 aux_sym_10208 X 0 with hV
  set V' : Bool → aux_sym_1797 → ZMod (p ^ (o + 1)) := fun b ω => aux_sym_1256.aux_sym_27 p (o + 1) (V b ω) with hV'
  set e : Unit × Fin (m + 1) → ℝ≥0 := Pi.single ((), ⟨o, ho⟩) 1
  set e' : Unit × Fin (o + 1) → ℝ≥0 := Pi.single ((), Fin.last o) 1 with aux_sym_7719
  set aux_sym_6643 : Matrix Unit Bool (AuxNs265 p) := matrixDef_132 ((p : AuxNs265 p) ^ c) with hw0
  have h_step_52538 : AuxNs2909 fun ω b => V' b ω := of_zmod_lem_24 hunif (k := fun _ => o + 1) fun _ => by omega
  obtain ⟨⟨N, hN, h_step_3933, h_step_3918⟩, N', hN', h_step_24539, h_step_29155⟩ :=
    levels p W D S U lam m hU hI ok o ho ξ aux_sym_444 ι aux_sym_10208 hξ h_step_26704 h_step_23599 hunif
  obtain ⟨C, hC⟩ := h_step_22198 p W D S U lam m hU hI ok o ho ι c u aux_sym_10208 N N' aux_sym_8282 h_step_23599 hunif h_step_3933 h_step_3918 h_step_24539 h_step_29155
  have hint : aux_sym_444 V' aux_sym_6643 e' = ξ V aux_sym_6643 e :=
    aux_sym_6674 p W D S U lam m hU hI ok o ho ξ aux_sym_444 hξ h_step_26704 V aux_sym_6643 hunif (aux_lem_6330 _) fun k => by
      cases k
      · exact ⟨1, by simp [hw0, matrixDef_132]⟩
      · exact ⟨(p : ℤ) ^ c, by simp [hw0, matrixDef_132]⟩
  have hy : aux_sym_444 V' aux_sym_6643 e' = S.G (aux_sym_9676 U) (o + 1) (o + 1)
      (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)) := by
    set L : Bool → ℤ := fun b => if b then (p : ℤ) ^ c else 1 with hL
    have aux_sym_9303 : L false = 1 := rfl
    have aux_sym_10077 : (Matrix.of fun (_ : Unit) β => ((L β : ℤ) : AuxNs265 p)) = aux_sym_6643 := by
      ext _ b
      cases b <;> simp [hL, hw0, matrixDef_132]
    have hY := AuxNs2131.of_zmod_lem_203 h_step_52538 L aux_sym_9303
    rw [← aux_sym_10077, AuxNs2131.matrix_zmod_of_nnreal_lem_3 h_step_26704.2 h_step_52538 L aux_sym_9303, aux_sym_7719, S.aux_lem_3686 ok.pf hY, Fin.val_last]
    congr 1
    funext ω
    have hle : o + 1 ≤ m + 1 := by omega
    simp only [Fintype.sum_bool, hL, hV', hV, zmodDef_166, ite_true, Bool.false_eq_true, ite_false, zero_mul, add_zero,
      Int.cast_one, one_mul, Int.cast_pow, Int.cast_natCast]
    rw [aux_sym_1256.aux_sym_3771 hle, aux_sym_1256.aux_sym_6601 hle, aux_sym_1256.zmod_eq_lem_170 hle (_ ^ c), map_pow, map_natCast]
    ring
  have htu : ((u : (aux_sym_7932 p)ˣ) : aux_sym_7932 p) = t := rfl
  have hx : eventuallyFilterDef_6 p (fun D => auxDef_4375 (N.tor p D (auxDef_10369 D u)) • S.G (aux_sym_9676 U) (o + 1) (o + 1)
      (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (ξ V (matrixDef_132 ((p : AuxNs265 p) ^ c * WittVector.teichmuller p t)) e) := by
    have h : eventuallyFilterDef_6 p (fun D => auxDef_4375 (N.tor p D (auxDef_10369 D u)) • ξ V aux_sym_6643 e) (ξ V (aux_sym_4969 true u aux_sym_6643) e) :=
      hN.2 aux_sym_6643 e u (aux_lem_6330 _)
    have aux_sym_9897 : aux_sym_4969 true u aux_sym_6643 = matrixDef_132 ((p : AuxNs265 p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b <;> simp [aux_sym_4969, hw0, matrixDef_132, htu, mul_comm]
    rw [aux_sym_9897, ← hint, hy] at h
    exact h
  have hx' : eventuallyFilterDef_6 p (fun D => auxDef_4375 (N'.tor p D (auxDef_10369 D u⁻¹)) • S.G (aux_sym_9676 U) (o + 1) (o + 1)
      (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (aux_sym_444 V' (matrixDef_132 ((p : AuxNs265 p) ^ c * WittVector.teichmuller p t)) e') := by
    have h : eventuallyFilterDef_6 p (fun D => auxDef_4375 (N'.tor p D (auxDef_10369 D u⁻¹)) • aux_sym_444 V' aux_sym_6643 e')
        (aux_sym_444 V' (aux_sym_4969 false u⁻¹ aux_sym_6643) e') :=
      hN'.2 aux_sym_6643 e' u⁻¹ (aux_lem_6330 _)
    have hfr : AuxNs564 (aux_sym_4969 false u⁻¹ aux_sym_6643) := by
      refine linearIndependent_unique_iff.2 fun h0 => ?_
      have := congrFun h0 false
      simp [aux_sym_4969, hw0, matrixDef_132, htu, ht] at this
    have hunit : aux_sym_444 V' (Matrix.of fun α l => WittVector.teichmuller p t * aux_sym_4969 false u⁻¹ aux_sym_6643 α l) e' =
        aux_sym_444 V' (aux_sym_4969 false u⁻¹ aux_sym_6643) e' := h_step_26704.2.unit V' (aux_sym_4969 false u⁻¹ aux_sym_6643) e' (fun _ => WittVector.teichmuller p t) h_step_52538 hfr
      fun _ => (Ne.isUnit ht).map (WittVector.teichmuller p)
    have aux_sym_10077 : (Matrix.of fun α l => WittVector.teichmuller p t * aux_sym_4969 false u⁻¹ aux_sym_6643 α l) =
        matrixDef_132 ((p : AuxNs265 p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b
      · simp [aux_sym_4969, hw0, matrixDef_132, htu, ← map_mul, mul_inv_cancel₀ ht]
      · simp [aux_sym_4969, hw0, matrixDef_132, mul_comm]
    rw [← hunit, aux_sym_10077, hy] at h
    exact h
  exact AuxNs2131.aux_eq_lem_11285 lim hx' hx ⟨C, hC⟩

end aux_sym_5167.aux_sym_10058.AuxNs4129
