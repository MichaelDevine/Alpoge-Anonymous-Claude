module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationNeZero3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyDefs
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq15
public import Proofs.Polynomial.PolyRingHomSubringEq

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {s : AuxNs1294} {d : ℕ} {Ω : Type}

namespace AuxStruct320

variable (V : AuxStruct320 s d Ω)

private theorem aux_lt_lem_826 : 0 < s.σ.auxDef_1669 := by
  have := s.σ.two_le
  unfold AuxNs38.auxDef_1669
  omega

private theorem poly_eq_lem_141 (c : s.σ.Γ) :
    ∃ G : V.AuxNs109[X][Y], AuxNs5820 s.σ.auxDef_1669 G ∧ ∀ o, G.map (mapRingHom (V.aux_sym_42 o)) = (V.C o).G c := by
  obtain ⟨G, -, -, hG⟩ := poly_exists_lem_11 (la := V.aux_sym_7090 c) s.σ.two_le
    (fun o => (V.admissible o).toAuxStruct) (fun o => ⟨_, (V.C o).aux_sym_4741 c⟩)
  have aux_sym_5060 : ∀ o, G.map (mapRingHom (V.aux_sym_42 o)) = (V.C o).G c := fun o =>
    (hG o).aux_lem_11925.aux_lem_392 ((V.C o).aux_sym_4741 c).aux_lem_11925
  refine ⟨G, AuxNs2579.ring_hom_lem_12.polynomial.of_poly_lem_288 fun o => ?_, aux_sym_5060⟩
  rw [aux_sym_5060]
  exact of_poly_lem_180 ((V.C o).aux_sym_4741 c).aux_lem_11925.monic
    (((V.C o).aux_sym_4741 c).poly_eq_lem_2 s.σ.two_le)

private theorem aux_lem_477 (A : s.σ.Γ) {w : ∀ o, (V.X o).K}
    (hw : w ∈ AuxNs1696 (fun o => (V.X o).F) V.J (fun o => (V.C o).aux_sym_10431 A) fun o => (V.C o).aux_sym_2797 A)
    {N : ∀ o, (V.X o).F[X][Y]} (hN : ∀ o, (V.C o).AuxNs1638 A (N o) (w o)) :
    ∃ q : V.AuxNs109[X][Y], ∀ o, q.map (mapRingHom (V.aux_sym_42 o)) = N o := by
  obtain ⟨G, h_step_40784, hG⟩ := poly_eq_lem_141 V A
  obtain ⟨P, Q, h⟩ := hw
  refine AuxNs2579.aux_eq_lem_3416 (x := fun o => (V.C o).aux_sym_10431 A)
    (y := fun o => (V.C o).aux_sym_2797 A) aux_lt_lem_826 h_step_40784
    (fun o => by rw [hG]; exact ((V.C o).aux_sym_4741 A).aux_lem_11925) Q P (fun o => (h o).1) N
    (fun o => (hN o).degree_lt) fun o => ?_
  have h2 := (h o).2
  rw [aux_eq_lem_9822, aux_eq_lem_9822] at h2
  rw [map_sub, map_mul, (hN o).eq, h2, sub_self]

private theorem aux_mem_lem_744 (A B : s.σ.Γ) (j : Fin 3) :
    (fun o => (V.C o).auxDef_13943 A B j) ∈
      AuxNs1696 (fun o => (V.X o).F) V.J (fun o => (V.C o).aux_sym_10431 A) fun o => (V.C o).aux_sym_2797 A := by
  have : (fun o => (V.C o).auxDef_13943 A B j) =
      ∑ a, ((V.aux_sym_7090 B j a : ℕ) : ∀ o, (V.X o).K) * fun o => V.e o a / auxDef_11738 (V.e o) (V.aux_sym_7090 A) 0 := by
    funext o
    simp [AuxNs3311.auxDef_13943, auxDef_11738, sumDef_201, Finset.sum_div, mul_div_assoc]
  rw [this]
  exact sum_mem fun a _ => mul_mem (natCast_mem _ _) (aux_mem_lem_1774 s.σ.two_le
    (fun o => (V.admissible o).toAuxStruct) (fun o => ⟨_, (V.C o).aux_sym_4741 A⟩) a)

private theorem aux_mem_lem_27 (A c : s.σ.Γ) :
    (fun o => (V.C o).aux_sym_382 c) ∈
      AuxNs1696 (fun o => (V.X o).F) V.J (fun o => (V.C o).aux_sym_10431 A) fun o => (V.C o).aux_sym_2797 A := by
  obtain ⟨G, -, hG⟩ := poly_eq_lem_141 V c
  obtain ⟨hu, aux_sym_6589⟩ := aux_mem_lem_2588 s.σ.two_le (fun o => (V.admissible o).toAuxStruct)
    (fun o => ⟨_, (V.C o).aux_sym_4741 A⟩) (V.aux_sym_7090 c)
  convert AuxNs1696.aux_mem_lem_1125 hu aux_sym_6589 (derivative G) using 1
  funext o
  rw [aux_eq_lem_9822, ← derivative_map, hG]

private theorem aux_sym_8037 (A : s.σ.Γ) (p : V.AuxNs109[X]) :
    (fun o => aeval ((V.C o).aux_sym_10431 A) (p.map (V.aux_sym_42 o))) ∈
      AuxNs1696 (fun o => (V.X o).F) V.J (fun o => (V.C o).aux_sym_10431 A) fun o => (V.C o).aux_sym_2797 A := by
  convert AuxNs1696.aux_lem_80 (F := fun o => (V.X o).F) (H := V.J) (x := fun o => (V.C o).aux_sym_10431 A)
    (y := fun o => (V.C o).aux_sym_2797 A) (Polynomial.C p) using 1
  funext o
  simp [aux_eq_lem_9822]

private theorem aeval_exists_lem_2 (A : s.σ.Γ) (o : Ω) :
    ∃ N, (V.C o).AuxNs1638 A N
      (aeval ((V.C o).aux_sym_10431 A) ((V.C o).aux_sym_8326 A ^ s.auxDef_6500) / (V.C o).aux_sym_382 A ^ s.σ.auxDef_1669) := by
  have hpd : 0 < s.σ.auxDef_1669 := aux_lt_lem_826
  have hle : s.σ.auxDef_1669 ≤ s.auxDef_6500 := by
    unfold AuxNs1294.auxDef_6500
    nlinarith
  have hP := ((V.C o).aux_sym_4741 A).aux_lem_11925
  have aux_sym_8921 : ((V.C o).G A).natDegree = s.σ.auxDef_1669 := ((V.C o).aux_sym_4741 A).poly_eq_lem_2 s.σ.two_le
  obtain ⟨U, W, hUW⟩ := poly_eq_lem_118 (n := s.σ.auxDef_1669) (G := (V.C o).G A) hpd aux_sym_8921.le
  have hY : (V.C o).aux_sym_382 A ≠ 0 := ((V.C o).aux_sym_4741 A).aux_sym_356.2.1
  have aux_sym_6589 := congrArg (aevalAeval ((V.C o).aux_sym_10431 A) ((V.C o).aux_sym_2797 A)) hUW
  rw [map_add, map_mul, map_mul, hP.aeval_eq_zero, zero_mul, zero_add, aevalAeval_C] at aux_sym_6589
  refine ⟨(derivative ((V.C o).G A) ^ (s.auxDef_6500 - s.σ.auxDef_1669) * W ^ s.auxDef_6500) %ₘ (V.C o).G A, ?_⟩
  convert (V.C o).of_poly_lem_186 A
    (derivative ((V.C o).G A) ^ (s.auxDef_6500 - s.σ.auxDef_1669) * W ^ s.auxDef_6500) using 1
  have aux_sym_5406 : (V.C o).aux_sym_382 A ^ s.auxDef_6500 =
      (V.C o).aux_sym_382 A ^ (s.auxDef_6500 - s.σ.auxDef_1669) * (V.C o).aux_sym_382 A ^ s.σ.auxDef_1669 := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [AuxNs3311.aux_sym_8326, map_pow, ← aux_sym_6589, div_eq_iff (pow_ne_zero _ hY), map_mul, map_pow, map_pow, mul_pow, aux_sym_5406]
  ring

private theorem poly_eq_lem_119 (A B : s.σ.Γ) :
    ∃ χ : V.AuxNs109[X][Y], ∀ o, χ.map (mapRingHom (V.aux_sym_42 o)) = (V.C o).polyDef_171 A B := by
  obtain ⟨G, h_step_40784, hG⟩ := poly_eq_lem_141 V A
  let L : AuxNs3029 Empty V.AuxNs109 :=
    { G := G, π := Polynomial.X, b := 0, ρ := 1, fld_1836 := 1, D := 1, num := fun e => e.elim,
      wt := fun e => e.elim }
  have hL : L.AuxNs1637 s.σ.auxDef_1669 1 := ⟨h_step_40784, ⟨coeff_X_one, natDegree_X_le⟩, mul_one 1⟩
  have hpr : (fun o => (V.C o).aux_sym_2205 A B) ∈
      AuxNs1696 (fun o => (V.X o).F) V.J (fun o => (V.C o).aux_sym_10431 A) fun o => (V.C o).aux_sym_2797 A :=
    mul_mem (pow_mem (aux_mem_lem_744 V A B 0) _) (aux_mem_lem_27 V A B)
  exact aux_eq_lem_9160 (η := fun o => (V.C o).aux_sym_288 (.inl A)) aux_lt_lem_826 one_pos hL
    (fun o => by
      show AuxNs2547 _ _ (G.map _)
      rw [hG]
      exact ((V.C o).aux_sym_4741 A).aux_lem_11925)
    (fun o => by
      show (V.C o).aux_sym_10431 A = aeval _ (Polynomial.C (V.aux_sym_42 o 1) *
        (Polynomial.X.map (V.aux_sym_42 o) - Polynomial.C (V.aux_sym_42 o 0)))
      simp)
    hpr (fun o => (V.C o).aux_lem_31316 A B)

private theorem aux_sym_7186 {M : ℕ} (hM : M ≠ 0) (m n : V.AuxNs109[X]) (hm : ∀ o, AuxNs5820 M (m.map (V.aux_sym_42 o)))
    (hc : ∀ o, IsCoprime (m.map (V.aux_sym_42 o)) (n.map (V.aux_sym_42 o))) :
    ∃ a : V.AuxNs109[X], ∀ o, (a.map (V.aux_sym_42 o)).degree < (m.map (V.aux_sym_42 o)).degree ∧
      m.map (V.aux_sym_42 o) ∣ 1 - a.map (V.aux_sym_42 o) * n.map (V.aux_sym_42 o) := by
  have h_step_14490 : m.natDegree ≤ M := AuxNs2579.ring_hom_lem_12.poly_le_lem_3 fun o => (hm o).2
  obtain ⟨p, q, -, hq, hpq⟩ := exists_mul_add_mul_eq_C_resultant m n h_step_14490 le_rfl (Or.inl hM)
  have hr0 : ∀ o, (resultant m n M n.natDegree).1 o ≠ 0 := fun o => by
    have e1 : (resultant m n M n.natDegree).1 o =
        resultant (m.map (V.aux_sym_42 o)) (n.map (V.aux_sym_42 o)) M n.natDegree := by
      rw [resultant_map_map]
      rfl
    rw [e1]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (f := V.aux_sym_42 o) (p := n))
    rw [hj, resultant_add_right_deg _ _ _ _ _ le_rfl, (hm o).1, one_pow, one_mul, ← (hm o).poly_eq_lem_2]
    exact resultant_ne_zero _ _ (hc o)
  let aux_sym_4077 : V.AuxNs109 := ⟨fun o => ((resultant m n M n.natDegree).1 o)⁻¹,
    AuxNs2579.aux_lem_242 (resultant m n M n.natDegree).2⟩
  refine ⟨Polynomial.C aux_sym_4077 * q, fun o => ⟨?_, ?_⟩⟩
  · rw [degree_eq_natDegree (hm o).aux_decl_332.ne_zero, (hm o).poly_eq_lem_2,
      Polynomial.map_mul, map_C]
    rw [← smul_eq_C_mul]
    exact (degree_smul_le _ _).trans_lt (degree_map_le.trans_lt hq)
  · have h1 := congrArg (Polynomial.map (V.aux_sym_42 o)) hpq
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C] at h1
    have h_step_12771 : Polynomial.C (V.aux_sym_42 o aux_sym_4077) * Polynomial.C (V.aux_sym_42 o (resultant m n M n.natDegree)) = 1 := by
      rw [← map_mul]
      simp [aux_sym_4077, hr0 o]
    refine ⟨Polynomial.C (V.aux_sym_42 o aux_sym_4077) * p.map (V.aux_sym_42 o), ?_⟩
    rw [Polynomial.map_mul, map_C]
    linear_combination (-Polynomial.C (V.aux_sym_42 o aux_sym_4077)) * h1 - h_step_12771

end AuxStruct320

theorem AuxStruct320.aux_exists_lem_190 (V : AuxStruct320 s d Ω) (A B : s.σ.Γ)
    (hm : ∀ o, AuxNs5820 (s.σ.auxDef_1669 * s.σ.auxDef_1669) ((V.C o).aux_sym_8730 A B))
    (hc : ∀ o, IsCoprime ((V.C o).aux_sym_8730 A B) ((V.C o).aux_sym_8326 A)) :
    ∃ P : AuxNs484 V.AuxNs109, ∀ o, (V.C o).AuxNs3973 A B (P.ringHomDef_94 (V.aux_sym_42 o)) := by
  classical
  obtain ⟨G, h_step_40784, hG⟩ := poly_eq_lem_141 V A
  choose aux_sym_9563 h_step_45970 h_step_34056 using fun o => (V.C o).aux_exists_lem_162 A B 1
  choose aux_sym_10849 h_step_3918 h_step_17518 using fun o => (V.C o).aux_exists_lem_162 A B 0
  obtain ⟨num, hnum⟩ := aux_lem_477 V A (mul_mem (aux_mem_lem_744 V A B 1) (aux_mem_lem_27 V A A)) h_step_45970
  obtain ⟨den, hden⟩ := aux_lem_477 V A (mul_mem (aux_mem_lem_744 V A B 0) (aux_mem_lem_27 V A A)) h_step_3918
  have h_step_46287 : ∀ o, (V.C o).AuxNs1638 A (num.map (mapRingHom (V.aux_sym_42 o)))
      ((V.C o).auxDef_13943 A B 1 * (V.C o).aux_sym_382 A) := fun o => by rw [hnum]; exact h_step_45970 o
  have h_step_6393 : ∀ o, (V.C o).AuxNs1638 A (den.map (mapRingHom (V.aux_sym_42 o)))
      ((V.C o).auxDef_13943 A B 0 * (V.C o).aux_sym_382 A) := fun o => by rw [hden]; exact h_step_3918 o
  set aux_sym_6050 : V.AuxNs109[X] := polyDef_142 s.σ.auxDef_1669 G ^ s.auxDef_6500 with hnB
  have hn : ∀ o, aux_sym_6050.map (V.aux_sym_42 o) = (V.C o).aux_sym_8326 A ^ s.auxDef_6500 := fun o => by
    rw [hnB, Polynomial.map_pow, ← eq_of_poly_ring_hom_lem_16, hG]
  obtain ⟨l, hl⟩ := AuxNs2579.poly_exists_lem_10 aux_sym_6050 fun o => by
    rw [hn]
    exact pow_ne_zero _ ((V.C o).aux_ne_zero_lem_217 A)
  choose aux_sym_4689 h_step_16365 using aeval_exists_lem_2 V A
  obtain ⟨pc, hpc⟩ := aux_lem_477 V A (AuxNs1696.aux_lem_535 (aux_sym_8037 V A aux_sym_6050)
    (pow_mem (aux_mem_lem_27 V A A) _)) (N := aux_sym_4689) fun o => by
      rw [hn]
      exact h_step_16365 o
  obtain ⟨χ, h_step_211⟩ := poly_eq_lem_119 V A B
  let lc : V.AuxNs109 := ⟨fun o => (((χ.coeff 0).coeff (s.σ.auxDef_1669 * s.σ.auxDef_1669)).1 o)⁻¹,
    AuxNs2579.aux_lem_242 ((χ.coeff 0).coeff _).2⟩
  have hlc : ∀ o, V.aux_sym_42 o lc = (V.C o).coeffDef_39 A B := fun o => by
    simp only [lc, AuxNs2579.aux_eq_lem_5229, AuxNs3311.coeffDef_39, ← h_step_211 o, coeff_map, coe_mapRingHom]
  have hpn : ∀ o, (Polynomial.C lc * χ.coeff 0).map (V.aux_sym_42 o) = (V.C o).aux_sym_8730 A B := fun o => by
    rw [Polynomial.map_mul, map_C, hlc, AuxNs3311.aux_sym_8730, ← h_step_211 o, coeff_map, coe_mapRingHom]
  have h_step_5612 : ∀ o, (V.C o).coeffDef_39 A B ≠ 0 := fun o => by
    have h1 := (hm o).1
    rw [AuxNs3311.aux_sym_8730, coeff_C_mul] at h1
    exact left_ne_zero_of_mul_eq_one h1
  choose aux_sym_3053 h_step_12667 using fun o => (V.C o).aeval_exists_lem A B (h_step_46287 o) (h_step_6393 o) (h_step_5612 o)
  have hw : (fun o => aeval ((V.C o).aux_sym_10431 A)
      ((aux_sym_6050 * (Polynomial.C lc * χ.coeff 0) ^ s.auxDef_6500).map (V.aux_sym_42 o)) /
      aevalAeval ((V.C o).aux_sym_10431 A) ((V.C o).aux_sym_2797 A) (aux_decl_533 ((V.C o).G A)
        (den.map (mapRingHom (V.aux_sym_42 o))) (num.map (mapRingHom (V.aux_sym_42 o))))) ∈
      AuxNs1696 (fun o => (V.X o).F) V.J (fun o => (V.C o).aux_sym_10431 A) fun o => (V.C o).aux_sym_2797 A := by
    refine AuxNs1696.aux_lem_535 (aux_sym_8037 V A _) ?_
    convert AuxNs1696.aux_lem_80 (F := fun o => (V.X o).F) (H := V.J) (x := fun o => (V.C o).aux_sym_10431 A)
      (y := fun o => (V.C o).aux_sym_2797 A) (aux_decl_533 G den num) using 1
    funext o
    rw [aux_eq_lem_9822, ← of_poly_ring_hom_lem_12, hG]
  obtain ⟨aux_sym_1733, hwc⟩ := aux_lem_477 V A hw (N := aux_sym_3053) fun o => by
    rw [Polynomial.map_mul, hn, Polynomial.map_pow, hpn]
    exact h_step_12667 o
  have hmo : ∀ o, AuxNs5820 (s.σ.auxDef_1669 * s.σ.auxDef_1669 * s.auxDef_6500)
      (((Polynomial.C lc * χ.coeff 0) ^ s.auxDef_6500).map (V.aux_sym_42 o)) := fun o => by
    rw [Polynomial.map_pow, hpn]
    refine of_poly_lem_180 ((hm o).aux_decl_332.pow _) ?_
    rw [(hm o).aux_decl_332.natDegree_pow, (hm o).poly_eq_lem_2]
    ring
  obtain ⟨a, ha⟩ := aux_sym_7186 V (by have := aux_lt_lem_826 (s := s); unfold AuxNs1294.auxDef_6500; positivity)
    _ aux_sym_6050 hmo fun o => by
      rw [Polynomial.map_pow, hpn, hn]
      exact (hc o).pow
  refine ⟨⟨num, den, pc, aux_sym_1733, aux_sym_6050, l, aux_sym_6050.natDegree, a, χ, lc⟩, fun o => ?_⟩
  refine ⟨h_step_46287 o, h_step_6393 o, hn o, hl.map _, ?_, h_step_211 o, hlc o, ?_, ?_, ?_⟩
  · show (V.C o).AuxNs1638 A (pc.map _) (aeval _ (aux_sym_6050.map (V.aux_sym_42 o)) / _)
    rw [hpc, hn]
    exact h_step_16365 o
  · show (V.C o).AuxNs1638 A (aux_sym_1733.map _) _
    rw [hwc, AuxNs484.eq_of_ring_hom_lem_337]
    convert h_step_12667 o using 2
    · show aeval _ (aux_sym_6050.map (V.aux_sym_42 o) * ((Polynomial.C lc * χ.coeff 0).map (V.aux_sym_42 o)) ^ s.auxDef_6500) = _
      rw [hn, hpn]
    · rfl
  · rw [AuxNs484.eq_of_ring_hom_lem_337, ← Polynomial.map_pow]
    exact (ha o).1
  · rw [AuxNs484.eq_of_ring_hom_lem_337, ← Polynomial.map_pow]
    exact (ha o).2

end aux_sym_5167.aux_sym_3096
