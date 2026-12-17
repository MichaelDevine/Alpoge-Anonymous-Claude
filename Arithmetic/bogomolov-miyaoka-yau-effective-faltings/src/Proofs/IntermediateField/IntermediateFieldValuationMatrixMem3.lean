import Proofs.IntermediateField.IntermediateFieldMatrixAlgHomEq4
import Proofs.IntermediateField.IntermediateFieldMatrixSubmodule14
import Proofs.Valuation.ValuationDerivationMatrixEq4
import Proofs.Valuation.ValuationMatrixSubmoduleLe
import Proofs.Valuation.ValuationMatrixSubmoduleEq
import Proofs.IntermediateField.IntermediateFieldValuationMatrixLe

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

open AuxNs18.AuxNs58 AuxNs897

theorem mem_of_valuation_nnreal_lem {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {ρ : ℕ} {b : Valuation Ω ℝ≥0}
    {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} {P : Finset S.aux_sym_10325} {ω : Ω} {io : S.aux_sym_10325 → Fin ρ} {la : Fin ρ → Ω}
    (h : AuxNs4645 b M P ω io la) {V : ValuationSubring F} (hV : AuxNs1608 b V) (a : F) (j : Fin ρ) :
    a • up F (Pi.single j (1 : Ω)) ∈ aux_sym_251 V a (aux_sym_241 F la) := by
  have h0 : la j ≠ 0 := fun e => by simpa [e] using h.size j
  have := aux_lem_24988 (hV (la j)⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (h.size j)))
    (aux_sym_1381 (V := V) a (show _ ∈ aux_sym_241 F la from ⟨j, rfl⟩))
  rwa [smul_comm, ← AuxNs5089.aux_sym_7291, ← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ h0] at this

theorem aux_sym_2655 : auxDef_13738 := by
  intro o hS hL L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G k ω la τ hF hG hR hl
  obtain ⟨d₀, hd⟩ := o.aux_sym_8134 L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF n G hG τ
  obtain ⟨⟨J, aux_sym_5952⟩, hs⟩ := hS L Ω F t hB hg E.X b S M hP.model P hP G k hR
  choose s hs using hs
  obtain ⟨Γ, hΓ⟩ := hL L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G k hF hR
  set B : Finset (aux_sym_5458 F ρ) := Finset.image₂ (· • ·) J (Finset.univ.image fun j => up F (Pi.single j (la j))) with h_step_14542
  have u0 := fun β => mul_ne_zero (hR.1.ne β) (pow_ne_zero (k β) (AuxNs163.aux_ne_zero_lem_559 (P := P) hP.model.pre β))
  have hB' : ∀ β V, aux_sym_6738 M P β V → aux_sym_5846 B V = aux_sym_251 V (G β * aux_sym_4166 M P β ^ k β) (aux_sym_241 F la) := fun β V hV => by
    rw [aux_sym_5846, h_step_14542, Finset.coe_image₂, aux_eq_lem_9957 (u0 β) (aux_sym_5952 β V hV), Finset.coe_image, Finset.coe_univ, Set.image_univ, aux_sym_241]
  have aux_sym_7296 : ∀ g ∈ B, g.2 = 0 := fun g hg => by
    simp only [h_step_14542, Finset.mem_image₂, Finset.mem_image] at hg
    obtain ⟨_, -, _, ⟨j, -, rfl⟩, rfl⟩ := hg
    simp [up]
  have gi : ∀ T : Finset (aux_sym_5458 F ρ), aux_sym_7356 (T.image fun g => (aux_sym_259 g 0 0 0 : AuxNs5020 Ω F ρ)) = T := fun T => by
    rw [aux_sym_7356, Finset.image_image]
    exact Finset.image_id
  set d := (d₀.image fun i => aux_sym_259 0 i.s (la * i.e) i.φ) ∪ (Γ ∪ B).image fun g => (aux_sym_259 g 0 0 0 : AuxNs5020 Ω F ρ) with h_step_12493
  have g1 : Γ ∪ B ⊆ aux_sym_7356 d := (gi _).ge.trans (Finset.image_subset_image Finset.subset_union_right)
  have g2 : ∀ g ∈ aux_sym_7356 d, g = 0 ∨ g ∈ Γ ∨ g ∈ B := fun g hg => by
    simp only [aux_sym_7356, h_step_12493, Finset.mem_image, Finset.mem_union] at hg
    obtain ⟨_, ⟨i, -, rfl⟩ | ⟨g, hg, rfl⟩, rfl⟩ := hg
    exacts [.inl rfl, .inr hg]
  have aux_sym_9551 : ∀ β ∈ P, up F (aux_sym_68 P io la β) ∈ aux_sym_241 F la := fun β h => ⟨io β, by simp [aux_sym_68, h]⟩
  have aux_sym_6979 : ∀ β, aux_sym_68 P io la (S.aux_sym_2786 β) = aux_sym_68 P io la β := fun β => by simp only [aux_sym_68, iff_of_finset_lem, hA.aux_sym_2786]
  refine ⟨d, ((P.image fun β => s β • up F (aux_sym_68 P io la β)) ∪ B).image fun g => aux_sym_259 g 0 0 0, ⟨fun i hi => ?_, ?_⟩,
    ⟨d₀, hd, fun V => ?_, fun i hi => ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi), rfl⟩⟩,
    fun β V hV => ?_, fun β V hV g hg => ?_, fun β V hV => ?_, fun β V hV => ?_⟩
  · simp only [h_step_12493, Finset.mem_image, Finset.mem_union] at hi
    obtain ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ := hi <;> rfl
  · have e : (la * ·) '' (aux_sym_4847 d₀ : Set (Fin ρ → Ω)) = insert 0 (.range fun j => Pi.single j (la j)) := by
      rw [hd.aux_sym_8325.2, Set.image_insert_eq, mul_zero, ← Set.range_comp]
      congr 2
      ext j i
      by_cases h : i = j <;> simp [h]
    rw [aux_sym_4847, h_step_12493, Finset.image_union, Finset.coe_union, Set.union_eq_self_of_subset_right, ← e]
    · simp [aux_sym_4847, Set.image_image, aux_sym_259]
    · have h0 : (0 : Fin ρ → Ω) ∈ (la * ·) '' (aux_sym_4847 d₀ : Set (Fin ρ → Ω)) := e ▸ Set.mem_insert _ _
      simp only [Finset.coe_image, Set.image_image, aux_sym_259, aux_sym_4847] at h0 ⊢
      rintro _ ⟨_, -, rfl⟩
      exact h0
  · simp only [aux_sym_6786, h_step_12493, Finset.sup_union, Finset.sup_image]
    exact sup_eq_left.2 (by simp [aux_sym_259])
  · rw [← (hΓ β V hV).1, show aux_sym_178 d V = (aux_sym_7356 d).sup fun g => V.valuation g.2 by rw [aux_sym_7356, Finset.sup_image]; rfl]
    refine le_antisymm (Finset.sup_le fun g hg => ?_) (Finset.sup_mono (Finset.subset_union_left.trans g1))
    obtain rfl | h | h := g2 g hg
    · simp
    · exact Finset.le_sup (f := fun g : aux_sym_5458 F ρ => V.valuation g.2) h
    · simp [aux_sym_7296 g h]
  · obtain rfl | h | h := g2 g hg
    · simp
    · refine aux_sym_2810 ?_ ((hΓ β V hV).2 g h)
      rintro _ (rfl | ⟨j, rfl⟩)
      · exact aux_sym_1381 _ (Set.mem_insert _ _)
      · exact aux_lem_29261 (Set.subset_insert _ _) (mem_of_valuation_nnreal_lem hl
          (fun _ ha => hV.1 _ (M.alg_hom_mem_of_valuation_nnreal_lem_2 o.k.aux_sym_5632 hP.model.toAuxStruct159 β ha)) _ j)
    · rw [aux_sym_7296 g h, zero_smul, sub_zero]
      exact aux_lem_29261 (Set.subset_insert _ _) ((hB' β V hV).le (Submodule.subset_span h))
  · rw [← hB' β V hV, gi]
    exact le_inf (Submodule.span_mono (Finset.subset_union_right.trans g1))
      (Submodule.span_mono Finset.subset_union_right)
  · have e : ∀ β₀ ∈ P, s β₀ • up F (aux_sym_68 P io la β₀) - (if β = β₀ ∨ S.aux_sym_2786 β = β₀ then G β₀ else 0) •
        up F (aux_sym_68 P io la β₀) ∈ aux_sym_251 V (G β * aux_sym_4166 M P β ^ k β) (aux_sym_241 F la) := fun β₀ h =>
      sub_smul (s β₀) _ (up F (aux_sym_68 P io la β₀)) ▸ aux_mem_lem_2274 (u0 β) (hs β₀ β V hV) (aux_sym_9551 β₀ h)
    rw [gi, aux_sym_5846, Finset.coe_union, Submodule.span_union, show Submodule.span V (B : Set (aux_sym_5458 F ρ)) = _ from
      hB' β V hV]
    refine le_antisymm (sup_le (Submodule.span_le.2 fun g hg => ?_) le_sup_right) (sup_le (aux_sym_2810 ?_) le_sup_right)
    · obtain ⟨β₀, h, rfl⟩ := Finset.mem_image.1 hg
      refine (Submodule.sub_mem_iff_left _ (Submodule.mem_sup_left ?_)).1 (Submodule.mem_sup_right (e β₀ h))
      split_ifs with h'
      · rcases h' with rfl | rfl
        · exact aux_sym_1381 _ rfl
        · exact aux_mem_lem_2274 (hR.1.ne β) (hV.1 _ (hR.1.aux_sym_2786 β)) (by rw [aux_sym_6979]; rfl)
      · simp
    · rintro _ rfl
      have m : ∀ β₀ ∈ P, β = β₀ ∨ S.aux_sym_2786 β = β₀ → G β₀ • up F (aux_sym_68 P io la β₀) ∈ Submodule.span V
          ↑(P.image fun β => s β • up F (aux_sym_68 P io la β)) ⊔ aux_sym_251 V (G β * aux_sym_4166 M P β ^ k β) (aux_sym_241 F la) := fun β₀ h h' => by
        have := e β₀ h
        rw [if_pos h'] at this
        exact (Submodule.sub_mem_iff_right _ (Submodule.mem_sup_left (Submodule.subset_span
          (Finset.mem_image_of_mem _ h)))).1 (Submodule.mem_sup_right this)
      by_cases h : β ∈ P
      · exact m β h (.inl rfl)
      by_cases h' : S.aux_sym_2786 β ∈ P
      · have := hR.1.aux_sym_2786 (S.aux_sym_2786 β)
        rw [S.aux_sym_5386, M.aux_lem_29337] at this
        exact mem_of_submodule_lem_78 (hR.1.ne _) (hV.1 _ this) (aux_sym_6979 β ▸ m _ h' (.inr rfl))
      · simp [aux_sym_68, h, h', AuxNs5089.aux_lem_32589]

theorem aux_sym_2196 : auxDef_13227 := by
  intro o hL L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hc hN hk hl hd
  obtain ⟨d₀, h₀, aux_sym_10045, hφ⟩ := hd.aux_sym_6542
  obtain ⟨l1, aux_sym_1247⟩ := hL L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G c d₀ hF hc h₀
  have pre := hP.model.pre
  have x0 := AuxNs163.aux_ne_zero_lem_559 (P := P) pre
  have aux_sym_6713 : ∀ β, M.gen E.X β ≠ 0 := fun β h => (o.aux_sym_3262.aux_sym_10060 L Ω F t hB E.X b S M pre).1.1.ne β (by simp [h])
  set τ := t - algebraMap L Ω c with hτ
  have h_step_23458 : τ ≠ 0 := fun e => by
    obtain ⟨δ, h1, h2, -⟩ := hE.lift
    rw [sub_eq_zero.1 e, h2] at h1
    exact zero_ne_one h1
  have nd : ∀ β ∈ P, w (io β) ≠ 0 ∧ la (io β) * w (io β) = ω ∧ b.1 ω ^ N = b.1 (w (io β)) ^ k β ∧
      b.1 (τ * E.κ (io β) / w (io β)) ≤ 1 ∧ b.1 ω ≤ 1 := fun β h => by
    have e : M.v (S.aux_sym_2786 β).1 (M.par β) = b.1 (w (io β)) := by
      rw [← pre.ext (S.aux_sym_2786 β).1, ← hA.width β h, map_mul, aux_eq_lem_2278 pre, mul_one]
    have aux_sym_6643 : b.1 (w (io β)) ≠ 0 := by
      rw [← e]
      simpa [aux_sym_4166, h] using x0 β
    have p := (hk.pow β h).2
    refine ⟨by simpa using aux_sym_6643, (algebraMap Ω F).injective ?_, e ▸ p, ?_, ?_⟩
    · rw [← hl.node β h, hA.width β h, map_mul, Algebra.smul_def]
    · rw [map_div₀, div_le_one₀ (zero_lt_iff.2 aux_sym_6643), ← e]
      exact l1 β h
    · rw [← pow_le_one_iff_of_nonneg zero_le hN.ne', p]
      exact pow_le_one₀ zero_le (pre.par β).1.2.2
  have aux_sym_10738 : ∀ j, b.1 (E.κ ⬝ᵥ Pi.single j (la j) * τ) ≤ 1 := fun j => by
    rw [dotProduct_single]
    by_cases h : ∃ β ∈ P, io β = j
    · obtain ⟨β, h, rfl⟩ := h
      obtain ⟨h1, h2, -, h4, h5⟩ := nd β h
      rw [show E.κ (io β) * la (io β) * τ = τ * E.κ (io β) / w (io β) * ω by rw [← h2]; field_simp, map_mul]
      exact mul_le_one' h4 h5
    · rw [hl.one j fun β h1 h2 => h ⟨β, h1, h2⟩, mul_one, mul_comm]
      exact hc.base j
  have aux_sym_8738 : ∀ e ∈ aux_sym_4847 d, e ∈ aux_decl_65 b.1 d := fun e he i hi => by
    rw [hd.aux_sym_8325.1 i hi, one_smul]
    exact Submodule.subset_span he
  have e1 : aux_sym_241 F la ⊆ up F '' aux_decl_65 b.1 d := by
    rintro _ ⟨j, rfl⟩
    exact ⟨_, aux_sym_8738 _ (hd.aux_sym_8325.2.ge (.inr ⟨j, rfl⟩)), rfl⟩
  refine ⟨fun V hV => ?_, c, fun v aux_sym_6589 => ?_⟩
  swap
  · obtain ⟨i, hi, -⟩ := Finset.mem_image.1 (hd.aux_sym_8325.2.ge (Set.mem_insert _ _))
    have := aux_sym_6589 i hi
    rw [hd.aux_sym_8325.1 i hi, one_smul, hd.aux_sym_8325.2] at this
    clear aux_sym_6589
    induction this using Submodule.span_induction with
    | mem e he =>
      obtain rfl | ⟨j, rfl⟩ := he
      exacts [by simp, aux_sym_10738 j]
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, add_mul]; exact b.1.map_add_le hx hy
    | smul a x _ hx => rw [Subring.smul_def, dotProduct_smul, smul_eq_mul, mul_assoc, map_mul]; exact mul_le_one' a.2 hx
  obtain ⟨β, hβ⟩ : ∃ β, aux_sym_6738 M P β V := by
    obtain ⟨β, h⟩ := o.aux_sym_3262.centre L Ω F t hB E.X b S M pre V hV
    rcases V.mem_or_inv_mem (aux_sym_4166 M P (S.aux_sym_2786 β) / aux_sym_4166 M P β) with h' | h'
    · exact ⟨β, h, h'⟩
    · exact ⟨S.aux_sym_2786 β, by rwa [M.aux_lem_29337], by rwa [S.aux_sym_5386, ← inv_div]⟩
  have sl : aux_sym_8292 E d₀ ⊆ aux_sym_8292 E d := fun _ ⟨i, hi, e⟩ => (hφ i hi).elim fun j h => ⟨j, h.1, by rw [h.2, e]⟩
  have xV := AuxNs6907.mem_of_valuation_nnreal_lem_2 hP hβ.1 β (.inl rfl)
  have aux_sym_6587 : ∀ (a a' : F) e, a' ≠ 0 → a * algebraMap Ω F (E.κ ⬝ᵥ e * τ) / a' ∈ V →
      a • linearMapFinsetDef_5 E.κ (up F e) ∈ aux_sym_251 V a' (aux_sym_8292 E d) := fun a a' e h0 h => by
    convert aux_mem_lem_2274 h0 h (sl (aux_sym_1247 β V hβ.1).1) using 1
    rw [← map_smul, aux_eq_lem_9958, AuxNs4457.alg_hom_eq_lem_242]
    simp [mul_assoc, h_step_23458]
  obtain ⟨z, m, aux_sym_7014, m1, aux_sym_619, aux_sym_2634, aux_sym_1112⟩ : ∃ z m : F, z ^ N * (aux_sym_4166 M P β ^ k β) ^ 2 ∈ V ∧ m ^ N / aux_sym_4166 M P β ^ k β ∈ V ∧
      (aux_sym_4166 M P β ^ 2)⁻¹ • up F (aux_sym_68 P io (1 : Fin ρ → Ω) β) = z • up F (aux_sym_68 P io la β) ∧
      z * algebraMap Ω F (E.κ ⬝ᵥ aux_sym_68 P io la β * τ) ∈ V ∧ aux_sym_7793 E.κ (up F (aux_sym_68 P io la β)) ∈ aux_sym_251 V m (aux_sym_8292 E d) := by
    by_cases h : β ∈ P ∨ S.aux_sym_2786 β ∈ P
    swap
    · exact ⟨0, 0, by simp [hN.ne'], by simp [hN.ne'], by simp [aux_sym_68, h, AuxNs5089.aux_lem_32589], by simp,
        by simp [aux_sym_68, h, AuxNs5089.aux_lem_32589, ← aux_eq_lem_9958]⟩
    obtain ⟨⟨h1, h2, h3, h4, -⟩, aux_sym_10106, h7⟩ : (w (io β) ≠ 0 ∧ la (io β) * w (io β) = ω ∧
        b.1 ω ^ N = b.1 (w (io β)) ^ k β ∧ b.1 (τ * E.κ (io β) / w (io β)) ≤ 1 ∧ b.1 ω ≤ 1) ∧ ω ≠ 0 ∧
        algebraMap Ω F (w (io β)) = aux_sym_4166 M P β * aux_sym_4166 M P (S.aux_sym_2786 β) := by
      simp only [aux_sym_4166, iff_of_finset_lem, h, if_true]
      rcases h with h | h
      · exact ⟨nd β h, (hk.pow β h).1, (hA.width β h).symm⟩
      · exact ⟨by simpa [hA.aux_sym_2786, hk.aux_sym_2786] using nd _ h, (hk.pow _ h).1,
          by simpa [hA.aux_sym_2786, S.aux_sym_5386, mul_comm] using (hA.width _ h).symm⟩
    have u1 := hV (ω ^ N / w (io β) ^ k β) (by simp [h3, h1])
    have aux_sym_8753 := hV (w (io β) ^ k β / ω ^ N) (by simp [h3, h1])
    have aux_sym_10939 := hV _ h4
    have a0 : algebraMap Ω F (la (io β)) ≠ 0 := by simpa using left_ne_zero_of_mul (h2 ▸ aux_sym_10106)
    have := x0 β
    have := x0 (S.aux_sym_2786 β)
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (hk.one β).2
    simp only [← h2, map_div₀, map_pow, map_mul, h7] at u1 aux_sym_8753 aux_sym_10939
    refine ⟨(aux_sym_4166 M P β ^ 2 * algebraMap Ω F (la (io β)))⁻¹, algebraMap Ω F ω, ?_, ?_, ?_, ?_, ?_⟩
    · convert mul_mem aux_sym_8753 (pow_mem hβ.2 e) using 1
      simp only [inv_pow, mul_pow, div_pow]
      field_simp
      ring
    · convert mul_mem u1 (pow_mem (AuxNs6907.mem_of_valuation_nnreal_lem_2 hP hβ.1 _ (.inr rfl)) (k β)) using 1
      simp only [← h2, map_mul, h7, mul_pow]
      field_simp
    · ext j
      · by_cases h' : j = io β <;> simp [up, aux_sym_68, h, h']
        field_simp
      · simp [up]
    · convert mul_mem aux_sym_10939 hβ.2 using 1
      simp only [aux_sym_68, h, if_true, dotProduct_single, map_mul]
      field_simp
    · rw [← one_smul F (aux_sym_7793 _ _)]
      refine aux_sym_6587 1 _ _ (by simpa using aux_sym_10106) ?_
      convert aux_sym_10939 using 1
      simp only [aux_sym_68, h, if_true, dotProduct_single, map_mul, ← h2, h7]
      field_simp
  have u0 := mul_ne_zero (hG.aux_sym_1281.ne β) (pow_ne_zero (k β) (x0 β))
  have aux_sym_9551 : aux_sym_68 P io la β ∈ aux_sym_4847 d := hd.aux_sym_8325.2.ge <| by
    unfold aux_sym_68
    split_ifs
    exacts [.inr ⟨_, rfl⟩, .inl rfl]
  refine ⟨G β, aux_sym_4166 M P β ^ k β, z, m, aux_sym_68 P io la β, (lam β, 1), hG.aux_sym_1281.ne β, pow_ne_zero _ (x0 β),
    by rw [aux_sym_10045, h₀.size β V hβ.1], ?_, aux_sym_8738 _ aux_sym_9551, ⟨1, _, aux_sym_9551, (one_smul _ _).symm⟩, pow_mem xV _, aux_sym_7014, m1, rfl,
    fun g hg => aux_lem_29261 (Set.insert_subset_insert e1) (aux_sym_619 ▸ hd.sec β V hβ g hg), fun g hg => ?_, aux_sym_1112,
    fun v aux_sym_6589 => ((hd.sub β V hβ).le.trans (sup_le le_sup_left ((aux_lem_29261 e1).trans le_sup_right)))
      (Submodule.subset_span aux_sym_6589),
    Submodule.mem_sup_left ((hd.sub β V hβ).ge (Submodule.mem_sup_left (aux_sym_1381 _ rfl)))⟩
  · rw [hd.top β V hβ, aux_sym_8248, ← o.fld_49 L Ω F t hB hg E.X E.l E.k hE.can b S M P hP β V hβ.1, mul_comm (G β), map_div₀]
    have : V.valuation (M.gen E.X β) ≠ 0 := by simpa using aux_sym_6713 β
    field_simp
  · rw [← sub_add_cancel g (g.2 • (lam β, 1)), ← aux_eq_lem_9958, map_add, map_smul]
    refine add_mem (mem_of_submodule_linear_map_lem_17 _ ?_ (aux_sym_619 ▸ hd.sec β V hβ g hg))
      (mem_of_submodule_lem_21 _ (fun s hs => aux_mem_lem_2274 u0 ?_ (sl hs)) (aux_sym_1247 β V hβ.1).2)
    · rintro _ (rfl | ⟨j, rfl⟩)
      · rw [map_smul, smul_smul]
        exact aux_sym_6587 _ _ _ u0 (by rwa [mul_assoc, mul_div_cancel_left₀ _ u0])
      · exact aux_sym_6587 _ _ _ u0 (by rw [mul_div_cancel_left₀ _ u0]; exact hV _ (aux_sym_10738 j))
    · obtain ⟨i, hi, rfl⟩ := AuxNs407.eq_of_finset_lem_207 hg
      rw [← div_div_eq_mul_div, ← aux_lem_474 V (div_ne_zero u0 (aux_sym_6713 β)), ← hd.top β V hβ]
      exact Finset.le_sup (f := fun i : AuxNs5020 Ω F ρ => V.valuation i.g.2) hi

end aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585
