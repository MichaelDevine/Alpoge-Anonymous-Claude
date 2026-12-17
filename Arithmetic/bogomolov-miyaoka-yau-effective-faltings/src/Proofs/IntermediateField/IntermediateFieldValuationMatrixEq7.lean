import Proofs.IntermediateField.IntermediateFieldValuationDerivation32
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

namespace AuxNs2049

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F]

theorem aux_lem_29337 {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) (β : S.aux_sym_10325) : M.AuxStruct4 (S.aux_sym_2786 β) = M.AuxStruct4 β := by
  ext a
  simp only [AuxStruct121.AuxStruct4, AuxStruct121.Over, Set.mem_ofPred_eq, S.aux_sym_5386]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem aux_sym_1375 {S : AuxNs5357 L} (β : S.aux_sym_10325) : S.aux_sym_2786 β ∈ S.aux_decl_114 ↔ β ∈ S.aux_decl_114 := by
  simp only [AuxNs5357.aux_decl_114, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S.aux_sym_5386]
  exact ne_comm

theorem iff_of_finset_lem_21 {S : AuxNs5357 L} (P : Finset S.aux_sym_10325) (β : S.aux_sym_10325) :
    (S.aux_sym_2786 β ∈ P ∨ S.aux_sym_2786 (S.aux_sym_2786 β) ∈ P) ↔ (β ∈ P ∨ S.aux_sym_2786 β ∈ P) := by
  rw [S.aux_sym_5386, or_comm]

theorem submodule_eq_lem_4 {W : Type} [AddCommGroup W] [Module F W] (V : ValuationSubring F) {g h q : W} {k r : F}
    (hk : k ∈ V) (hk' : k⁻¹ ∈ V) (aux_sym_6142 : k ≠ 0) (hr : r ∈ V) (e : h = k • (r • g + q)) :
    Submodule.span V ({g, h} : Set W) = Submodule.span V {q, g} := by
  have hq : q = k⁻¹ • h - r • g := by
    rw [e, smul_smul, inv_mul_cancel₀ aux_sym_6142, one_smul, add_sub_cancel_left]
  apply le_antisymm
  · refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨Submodule.subset_span (by simp),
      Set.singleton_subset_iff.2 ?_⟩)
    rw [e]
    exact aux_lem_24988 hk (add_mem (aux_lem_24988 hr (Submodule.subset_span (by simp)))
      (Submodule.subset_span (by simp)))
  · refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨?_,
      Set.singleton_subset_iff.2 (Submodule.subset_span (by simp))⟩)
    rw [hq]
    exact sub_mem (aux_lem_24988 hk' (Submodule.subset_span (by simp)))
      (aux_lem_24988 hr (Submodule.subset_span (by simp)))

theorem submodule_of_valuation_nnreal_lem_2 {ρ : ℕ} {b : Valuation Ω ℝ≥0} {d : Finset (AuxNs5020 Ω F ρ)} (V : ValuationSubring F)
    (hV : AuxNs1608 b V) (hc : ∀ i ∈ d, i.c = 1)
    (aux_sym_2136 : (aux_sym_4847 d : Set (Fin ρ → Ω)) = insert 0 (Set.range fun j => Pi.single j 1)) (aux_sym_8036 : d.Nonempty) (u : F) :
    Submodule.span V ((fun e => u • up F e) '' aux_decl_65 b d) =
      Submodule.span V ((u • ·) '' Set.range fun j : Fin ρ => ((Pi.single j 1 : Fin ρ → F), (0 : F))) := by
  have h_step_13455 : ∀ j, (Pi.single j (1 : Ω) : Fin ρ → Ω) ∈ aux_decl_65 b d := fun j i hi => by
    rw [hc i hi, one_smul]
    exact Submodule.subset_span (by rw [aux_sym_2136]; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have hint : ∀ v ∈ aux_decl_65 b d, ∀ j, b (v j) ≤ 1 := by
    intro v aux_sym_6589 j
    obtain ⟨i, hi⟩ := aux_sym_8036
    have hv' := aux_sym_6589 i hi
    rw [hc i hi, one_smul] at hv'
    clear aux_sym_6589
    induction hv' using Submodule.span_induction with
    | mem x hx =>
      rw [aux_sym_2136] at hx
      rcases hx with rfl | ⟨k, rfl⟩
      · simp
      · by_cases h : j = k
        · subst h; simp
        · simp [h]
    | zero => simp
    | add x y _ _ hx hy => exact (b.map_add _ _).trans (max_le hx hy)
    | smul a x _ hx =>
      change b (a * x j) ≤ 1
      rw [map_mul]
      exact mul_le_one' ((Valuation.mem_integer_iff _ _).1 a.2) hx
  have aux_sym_10764 : ∀ e : Fin ρ → Ω, up F e = ∑ j, algebraMap Ω F (e j) • ((Pi.single j 1 : Fin ρ → F), (0 : F)) := by
    intro e
    refine Prod.ext (funext fun k => ?_) ?_ <;>
      simp [up, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, Algebra.smul_def]
  have h_step_42983 : ∀ j, up F (Pi.single j (1 : Ω)) = ((Pi.single j 1 : Fin ρ → F), (0 : F)) := by
    intro j
    refine Prod.ext (funext fun k => ?_) ?_
    · by_cases h : k = j
      · subst h; simp [up]
      · simp [up, h]
    · simp [up]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨e, he, rfl⟩
    simp only
    rw [aux_sym_10764 e, Finset.smul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [smul_comm]
    exact aux_lem_24988 (hV _ (hint e he j)) (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨_, h_step_13455 j, by simp only [h_step_42983]⟩

theorem eq_of_finset_lem_260 {S : AuxNs5357 L} {ρ : ℕ} (X : Frame Ω F) (M : AuxStruct121 Ω F S) (P : Finset S.aux_sym_10325)
    (lam : S.aux_sym_10325 → Fin ρ → F) (io : S.aux_sym_10325 → Fin ρ) (β : S.aux_sym_10325) (u : F)
    (h_step_40805 : ∀ j, lam (S.aux_sym_2786 β) j = lam β j +
      if (β ∈ P ∨ S.aux_sym_2786 β ∈ P) ∧ j = io β then M.gen X β / (M.par β * M.par (S.aux_sym_2786 β)) else 0)
    (hx : aux_sym_4166 M P β ≠ 0) (hy : aux_sym_4166 M P (S.aux_sym_2786 β) ≠ 0) (hg : M.gen X β ≠ 0) (hg' : M.gen X (S.aux_sym_2786 β) ≠ 0) :
    u • aux_sym_10943 X M P lam (S.aux_sym_2786 β) = (M.gen X β / M.gen X (S.aux_sym_2786 β)) •
      ((aux_sym_4166 M P (S.aux_sym_2786 β) / aux_sym_4166 M P β) • (u • aux_sym_10943 X M P lam β) +
        (u / aux_sym_4166 M P β) • up F (if β ∈ P ∨ S.aux_sym_2786 β ∈ P then Pi.single (io β) (1 : Ω) else 0)) := by
  by_cases hc : β ∈ P ∨ S.aux_sym_2786 β ∈ P
  · have e1 : aux_sym_4166 M P β = M.par β := ite_eq_left_of_eq_true _ _ (eq_true hc)
    have e2 : aux_sym_4166 M P (S.aux_sym_2786 β) = M.par (S.aux_sym_2786 β) := ite_eq_left_of_eq_true _ _ (eq_true ((iff_of_finset_lem_21 P β).2 hc))
    rw [e1] at hx ⊢
    rw [e2] at hy ⊢
    refine Prod.ext (funext fun j => ?_) ?_
    · by_cases hj : j = io β
      · subst hj
        simp [aux_sym_10943, up, h_step_40805, hc, e1, e2]
        field_simp
      · simp [aux_sym_10943, up, h_step_40805, hc, hj, e1, e2]
        field_simp
    · simp [aux_sym_10943, up, e1, e2]
      field_simp
  · have e1 : aux_sym_4166 M P β = 1 := ite_eq_right_of_eq_false _ _ (eq_false hc)
    have e2 : aux_sym_4166 M P (S.aux_sym_2786 β) = 1 := ite_eq_right_of_eq_false _ _ (eq_false (mt (iff_of_finset_lem_21 P β).1 hc))
    rw [e1, e2]
    refine Prod.ext (funext fun j => ?_) ?_
    · simp [aux_sym_10943, up, h_step_40805, hc, e1, e2]
      field_simp
    · simp [aux_sym_10943, up, e1, e2]
      field_simp

theorem aux_lem_611 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a x g l : Γ) (hg : g ≠ 0) :
    (a * (x / g)) ^ 3 * (l * g ^ 3) = (x * a) ^ 3 * l := by
  rw [mul_pow, div_pow, mul_pow]
  calc a ^ 3 * (x ^ 3 / g ^ 3) * (l * g ^ 3) = a ^ 3 * (x ^ 3 / g ^ 3 * g ^ 3) * l := by ac_rfl
    _ = (x ^ 3 * a ^ 3) * l := by rw [div_mul_cancel₀ _ (pow_ne_zero 3 hg), mul_comm (a ^ 3)]

end AuxNs2049

theorem aux_sym_4090 : auxDef_2191 := by
  intro k aux_sym_3262 hC L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hc hd V hV
  have aux_sym_3024 := hP.model
  obtain ⟨i₀, hi₀, -⟩ := hd.base
  have key : ∀ β, (∀ a ∈ M.AuxStruct4 β, a ∈ V) → aux_sym_4166 M P (S.aux_sym_2786 β) / aux_sym_4166 M P β ∈ V → AuxNs3805 t E b.1 d V := by
    intro β hO hr
    have h_step_27837 : ∀ a ∈ M.AuxStruct4 (S.aux_sym_2786 β), a ∈ V := by
      rw [AuxNs2049.aux_lem_29337]
      exact hO
    have hcan := hC L Ω F t hB hg E.X E.l E.k hE.can b S M P hP β V hO
    have h_step_3036 := hC L Ω F t hB hg E.X E.l E.k hE.can b S M P hP (S.aux_sym_2786 β) V h_step_27837
    have h_step_50472 : max 1 (V.valuation (algebraMap Ω F t)) ^ E.k ≠ 0 :=
      pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    have hl : E.l.sup V.valuation ≠ 0 := fun h => h_step_50472 (by rw [← hcan, h, zero_mul])
    have aux_sym_10642 : V.valuation (M.gen E.X β) ≠ 0 := fun h => h_step_50472 (by rw [← hcan, h]; simp)
    have h_step_52591 : V.valuation (M.gen E.X (S.aux_sym_2786 β)) ≠ 0 := fun h => h_step_50472 (by rw [← h_step_3036, h]; simp)
    have h_step_3236 : V.valuation (M.gen E.X β) = V.valuation (M.gen E.X (S.aux_sym_2786 β)) :=
      (pow_left_inj₀ zero_le zero_le three_ne_zero).1 (mul_left_cancel₀ hl (hcan.trans h_step_3036.symm))
    have hg0 : M.gen E.X β ≠ 0 := fun h => aux_sym_10642 (by rw [h, map_zero])
    have h_step_12876 : M.gen E.X (S.aux_sym_2786 β) ≠ 0 := fun h => h_step_52591 (by rw [h, map_zero])
    have hk : V.valuation (M.gen E.X β / M.gen E.X (S.aux_sym_2786 β)) = 1 := by
      rw [map_div₀, h_step_3236, div_self h_step_52591]
    have h_step_24308 : M.gen E.X β / M.gen E.X (S.aux_sym_2786 β) ∈ V := (V.valuation_le_one_iff _).1 hk.le
    have h_step_33412 : (M.gen E.X β / M.gen E.X (S.aux_sym_2786 β))⁻¹ ∈ V :=
      (V.valuation_le_one_iff _).1 (by rw [map_inv₀, hk, inv_one])
    have hxy : aux_sym_4166 M P β ≠ 0 ∧ aux_sym_4166 M P (S.aux_sym_2786 β) ≠ 0 := by
      by_cases hc : β ∈ P ∨ S.aux_sym_2786 β ∈ P
      · have hn : β ∈ S.aux_decl_114 :=
          hc.elim (fun h => hP.sub h) fun h => (AuxNs2049.aux_sym_1375 β).1 (hP.sub h)
        obtain ⟨c₀, hc₀, -, he⟩ := (aux_sym_3024.par β).2.2 hn
        have hpp : M.par β * M.par (S.aux_sym_2786 β) ≠ 0 := by
          rw [he]
          exact (map_ne_zero _).2 hc₀
        have e1 : aux_sym_4166 M P β = M.par β := ite_eq_left_of_eq_true _ _ (eq_true hc)
        have e2 : aux_sym_4166 M P (S.aux_sym_2786 β) = M.par (S.aux_sym_2786 β) :=
          ite_eq_left_of_eq_true _ _ (eq_true ((AuxNs2049.iff_of_finset_lem_21 P β).2 hc))
        rw [e1, e2]
        exact ⟨left_ne_zero_of_mul hpp, right_ne_zero_of_mul hpp⟩
      · have e1 : aux_sym_4166 M P β = 1 := ite_eq_right_of_eq_false _ _ (eq_false hc)
        have e2 : aux_sym_4166 M P (S.aux_sym_2786 β) = 1 :=
          ite_eq_right_of_eq_false _ _ (eq_false (mt (AuxNs2049.iff_of_finset_lem_21 P β).1 hc))
        rw [e1, e2]
        exact ⟨one_ne_zero, one_ne_zero⟩
    have hxV : aux_sym_4166 M P β ∈ V := by
      unfold aux_sym_4166
      split_ifs
      · exact hO _ (aux_sym_3024.par β).1
      · exact V.one_mem
    have hrel := AuxNs2049.eq_of_finset_lem_260 E.X M P lam io β (G β) (hF.aux_sym_1727 β) hxy.1 hxy.2 hg0 h_step_12876
    have hball : ∀ j, (Pi.single j (1 : Ω) : Fin ρ → Ω) ∈ aux_decl_65 b.1 d := fun j i hi => by
      rw [hd.aux_sym_8325.1 i hi, one_smul]
      exact Submodule.subset_span (by rw [hd.aux_sym_8325.2]; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩)
    refine ⟨G β, aux_sym_4166 M P β, (G β • aux_sym_10943 E.X M P lam β).2, hG.aux_sym_1281.ne β, hxy.1, ?_, (hd.size β V hO).symm,
      hxV, ⟨if β ∈ P ∨ S.aux_sym_2786 β ∈ P then Pi.single (io β) 1 else 0, ?_, ?_, (G β • aux_sym_10943 E.X M P lam β).1, ?_⟩, ?_⟩
    · simp only [aux_sym_10943, Prod.smul_snd, smul_eq_mul, mul_one]
      exact mul_ne_zero (hG.aux_sym_1281.ne β) (div_ne_zero hxy.1 hg0)
    · split_ifs
      · exact hball _
      · intro i _
        rw [smul_zero]
        exact zero_mem _
    · refine ⟨if β ∈ P ∨ S.aux_sym_2786 β ∈ P then 1 else 0, Pi.single (io β) 1,
        by rw [hd.aux_sym_8325.2]; exact Set.mem_insert_of_mem _ ⟨io β, rfl⟩, ?_⟩
      split_ifs <;> simp
    · change aux_sym_5846 (aux_sym_7356 d) V = _
      rw [hd.span β V hO, Set.image_union, Submodule.span_union, Submodule.span_union,
        AuxNs2049.submodule_of_valuation_nnreal_lem_2 V hV hd.aux_sym_8325.1 hd.aux_sym_8325.2 ⟨i₀, hi₀⟩ (G β), Set.image_insert_eq, Set.image_singleton,
        Prod.mk.eta, AuxNs2049.submodule_eq_lem_4 V h_step_24308 h_step_33412 (div_ne_zero hg0 h_step_12876) hr hrel]
    · simp only [aux_sym_10943, Prod.smul_snd, smul_eq_mul, mul_one]
      rw [aux_sym_8248, ← hcan, map_mul, map_mul, map_div₀]
      exact AuxNs2049.aux_lem_611 _ _ _ _ aux_sym_10642
  obtain ⟨β, hβ⟩ := aux_sym_3262.centre L Ω F t hB E.X b S M aux_sym_3024.pre V hV
  rcases V.mem_or_inv_mem (aux_sym_4166 M P (S.aux_sym_2786 β) / aux_sym_4166 M P β) with h | h
  · exact key β hβ h
  · refine key (S.aux_sym_2786 β) (by rw [AuxNs2049.aux_lem_29337]; exact hβ) ?_
    rwa [S.aux_sym_5386, ← inv_div]

end aux_sym_5167.AuxNs6225.AuxNs18
