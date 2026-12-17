import Proofs.IntermediateField.IntermediateFieldValuationDerivation32
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

namespace AuxNs3

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F]

theorem aux_sym_1976 (k : AuxStruct41) (aux_sym_3262 : AuxStruct222) {t : Ω} (hB : AuxNs311 L t) (X : Frame Ω F) (b : aux_sym_3292 L t)
    {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} {P : Finset S.aux_sym_10325} (hP : AuxStruct266 X b.1 M P) (i : S.ι) : 0 ≤ S.d i := by
  have hpre := hP.model.pre
  obtain ⟨⟨h_step_41509, hK0, hds⟩, -⟩ := aux_sym_3262.aux_sym_10060 L Ω F t hB X b S M hpre
  obtain ⟨-, hmul⟩ := aux_sym_3262.mul L Ω F t hB X b S M hpre
  obtain ⟨aux_sym_7114, h_step_2254, h_step_38136⟩ := (hmul _ h_step_41509).1 3
  obtain ⟨-, aux_sym_3753, aux_sym_8036, h_step_6366, -⟩ := aux_sym_3262.one L Ω F t hB X b S M hpre _ aux_sym_7114
  obtain ⟨-, -, aux_sym_8921⟩ := aux_sym_3262.deg L Ω F t hB X b S M hpre _ aux_sym_7114
  obtain ⟨P₀⟩ := (@k.aux_sym_5632.fld_2430 L (S.K i) _ _ _ _).nonempty
  set β : S.aux_sym_10325 := ⟨i, P₀⟩ with hβ
  obtain ⟨s, hs, aux_sym_7077, aux_sym_398⟩ := hP.gen β
  have h_step_18983 := (k.form.aux_sym_5384 L Ω F t hB X b S M hpre 3 (by norm_num) s hs).2
  have h_step_2971 : aux_sym_2075 M ((M.gen X)⁻¹ ^ (3 : ℤ)) = (3 : ℤ) • X.K := by
    rw [h_step_2254, hK0]
  have hmem : s ∈ auxDef_3305 M ((M.gen X)⁻¹ ^ (3 : ℤ)) := by
    refine (h_step_6366 s).2 ⟨?_, ?_⟩
    · rw [h_step_2971]
      simpa [Frame.R] using hs
    · refine Finset.sup_le fun j _ => ?_
      have hj : M.aux_sym_4658 X 3 j s ≤ 1 := by
        rw [h_step_18983] at aux_sym_7077
        exact (Finset.le_sup (f := fun i => M.aux_sym_4658 X 3 i s) (Finset.mem_univ j)).trans aux_sym_7077
      rw [(h_step_38136 j).2.2, (hds j).2]
      simpa [AuxStruct121.aux_sym_4658, map_div₀, map_zpow₀] using hj
  have ha : s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β ∈ M.AuxStruct4 β := hmem β
  have heq : s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β = s * M.gen X β ^ 3 := by
    simp [div_eq_mul_inv]
  have hR := ((aux_sym_3262.rings L Ω F t hB X b S M hpre).2 β).2.2.2 _ ha
  have h_step_33668 : M.ev β (s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β) ≠ 0 := by
    rw [heq]
    exact aux_sym_398
  obtain ⟨ha0, h_step_25762⟩ := hR.2.2.2.mp h_step_33668
  have hv1 : M.v β.1 (s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β) = 1 := by
    have h1 := ha.2.1
    have h2 := h_step_25762.2.1
    rw [map_inv₀] at h2
    have hpos : M.v β.1 (s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β) ≠ 0 := by
      simpa using ha0
    exact le_antisymm h1 (by rwa [inv_le_one₀ (pos_iff_ne_zero.mpr hpos)] at h2)
  have h_step_50002 : ((M.gen X)⁻¹ ^ (3 : ℤ)) β ≠ 0 := aux_sym_7114.ne β
  have hvs : M.v β.1 s = nnrealISupDef M ((M.gen X)⁻¹ ^ (3 : ℤ)) β.1 := by
    rw [(aux_sym_3753 β).2.2.1]
    rw [map_div₀] at hv1
    exact (div_eq_one_iff_eq ((M.v β.1).ne_zero_iff.mpr h_step_50002)).mp hv1
  have h0 := aux_sym_8921 s hmem β.1 hvs
  rw [(h_step_38136 β.1).2.1, (hds β.1).1] at h0
  simpa [hβ] using h0

end AuxNs3

theorem aux_sym_411 : auxDef_2981 := by
  intro k aux_sym_3262 L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP
  have hpre := hM.pre
  have hd : ∀ i, 0 ≤ S.d i := AuxNs3.aux_sym_1976 k aux_sym_3262 hB X b hP
  have hsum := k.model.degree L Ω F t hB X b S M hpre
  obtain ⟨⟨h_step_41509, hK0, hds⟩, -⟩ := aux_sym_3262.aux_sym_10060 L Ω F t hB X b S M hpre
  obtain ⟨-, hmul⟩ := aux_sym_3262.mul L Ω F t hB X b S M hpre
  have aux_sym_5406 : ∀ n : ℕ, AuxStruct59 M ((M.gen X)⁻¹ ^ (n : ℤ)) ∧ aux_sym_2075 M ((M.gen X)⁻¹ ^ (n : ℤ)) = n • X.K ∧
      ∀ i, auxDef_3817 M ((M.gen X)⁻¹ ^ (n : ℤ)) i = n * S.d i := by
    intro n
    obtain ⟨h1, h2, h3⟩ := (hmul _ h_step_41509).1 n
    exact ⟨h1, by rw [h2, hK0, natCast_zsmul], fun i => by rw [(h3 i).2.1, (hds i).1]⟩
  refine ⟨hd, ?_, ?_⟩
  · have aux_sym_8036 : (fun i => S.d i) ≠ 0 := by
      intro h
      have h0 : ∑ i, S.d i = 0 := Finset.sum_eq_zero fun i _ => by simpa using congrFun h i
      omega
    obtain ⟨n₀, aux_sym_1699, h_step_22868, h_step_37899, hle⟩ := (aux_sym_3262.aux_sym_10388 L Ω F t hB X b S M hpre).2 (fun i => S.d i)
      (∑ j, (S.d j + S.val j) + 3) (Pi.le_def.mpr fun i => hd i) aux_sym_8036
    refine ⟨n₀, fun n hn => ⟨(M.gen X)⁻¹ ^ (n : ℤ) * aux_sym_1699, ?_⟩⟩
    obtain ⟨h_step_49339, h_step_21385, hdn⟩ := aux_sym_5406 n
    obtain ⟨hG, hK, aux_sym_6589⟩ := (hmul _ h_step_49339).2.1 aux_sym_1699 h_step_22868
    refine ⟨hG, by rw [hK, h_step_21385, h_step_37899, add_zero], fun i => ?_⟩
    rw [(aux_sym_6589 i).2.1, hdn i]
    have h1 := hle n hn i
    have h2 : S.d i + S.val i ≤ ∑ j, (S.d j + S.val j) :=
      Finset.single_le_sum (f := fun j => S.d j + (S.val j : ℤ))
        (fun j _ => add_nonneg (hd j) (Nat.cast_nonneg _)) (Finset.mem_univ i)
    omega
  · intro h_step_34090 n hn3
    have aux_sym_1515 : ∀ i, S.val i = 0 := fun i => by simp [AuxNs5357.val, h_step_34090]
    have h_step_19063 : ∀ β : S.aux_sym_10325, S.aux_sym_2786 β = β := fun β => by
      by_contra h
      have hmem : β ∈ S.aux_decl_114 := by simpa [AuxNs5357.aux_decl_114] using h
      simp [h_step_34090] at hmem
    have hconn := k.conn L Ω F t hB hg X b S M hM
    have aux_sym_3753 : ∀ i j : S.ι, i = j := fun i j => by
      have hu := hconn {i} (Set.singleton_nonempty i) (fun β hβ => by rw [h_step_19063]; exact hβ)
      have hj : j ∈ ({i} : Set S.ι) := hu ▸ Set.mem_univ j
      exact (Set.mem_singleton_iff.mp hj).symm
    refine ⟨(M.gen X)⁻¹ ^ (n : ℤ), (aux_sym_5406 n).1, (aux_sym_5406 n).2.1, fun i => ?_⟩
    rw [(aux_sym_5406 n).2.2 i, aux_sym_1515 i]
    have hdi : ∑ j, S.d j = S.d i :=
      Finset.sum_eq_single i (fun j _ hj => absurd (aux_sym_3753 j i) hj) (by simp)
    have h2 : 2 ≤ S.d i := by omega
    have h3 : (3 : ℤ) ≤ n := by exact_mod_cast hn3
    push_cast
    nlinarith

end aux_sym_5167.AuxNs6225.AuxNs18
