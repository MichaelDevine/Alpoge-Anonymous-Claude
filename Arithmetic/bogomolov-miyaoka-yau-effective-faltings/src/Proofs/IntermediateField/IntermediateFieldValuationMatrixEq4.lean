import Proofs.IntermediateField.IntermediateFieldValuationDerivation32
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

namespace AuxNs2708

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

omit [Algebra L Ω] in
theorem aux_lem_29337 {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) (β : S.aux_sym_10325) : M.AuxStruct4 (S.aux_sym_2786 β) = M.AuxStruct4 β := by
  ext a
  simp only [AuxStruct121.AuxStruct4, AuxStruct121.Over, S.aux_sym_5386]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem aux_iff_lem_1779 {S : AuxNs5357 L} (β : S.aux_sym_10325) : β ∈ S.aux_decl_114 ↔ S.aux_sym_2786 β ≠ β := by
  simp [AuxNs5357.aux_decl_114]

theorem aux_sym_1375 {S : AuxNs5357 L} {β : S.aux_sym_10325} (h : β ∈ S.aux_decl_114) : S.aux_sym_2786 β ∈ S.aux_decl_114 := by
  rw [aux_iff_lem_1779] at h ⊢
  intro e
  rw [S.aux_sym_5386] at e
  exact h e.symm

omit [Algebra L Ω] in
theorem mem_of_alg_hom_lem_29 [AuxNs699 Ω F] (hC : AuxNs2638) {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} {β : S.aux_sym_10325} {c : Ω}
    {q : F} (hp : M.par β ∈ M.AuxStruct4 β) (hp' : M.par (S.aux_sym_2786 β) ∈ M.AuxStruct4 β)
    (hc : M.par β * M.par (S.aux_sym_2786 β) = algebraMap Ω F c) (hc0 : c ≠ 0) (aux_sym_6589 : M.v β.1 (M.par β) = 1)
    (hv' : M.v (S.aux_sym_2786 β).1 (M.par (S.aux_sym_2786 β)) = 1) (h1 : q * M.par β ∈ M.AuxStruct4 β)
    (h2 : q * M.par (S.aux_sym_2786 β) ∈ M.AuxStruct4 β) : q ∈ M.AuxStruct4 β := by
  have hpq : M.par β * M.par (S.aux_sym_2786 β) ≠ 0 := by
    rw [hc]
    exact (map_ne_zero _).2 hc0
  have hpne : M.par β ≠ 0 := left_ne_zero_of_mul hpq
  have h_step_40868 : M.par (S.aux_sym_2786 β) ≠ 0 := right_ne_zero_of_mul hpq
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · by_cases hq : q = 0
    · exact Or.inl hq
    have e := hC.aux_sym_7194 Ω F x _ _ hpne h_step_40868
    rw [hc, hC.fld_124 Ω F x c hc0] at e
    have a1 := (hp.1 x hx).resolve_left hpne
    have a2 := (hp'.1 x hx).resolve_left h_step_40868
    have e2 := hC.aux_sym_7194 Ω F x q (M.par β) hq hpne
    have a3 := (h1.1 x hx).resolve_left (mul_ne_zero hq hpne)
    exact Or.inr (by omega)
  · have h := h1.2.1
    rwa [map_mul, aux_sym_6589, mul_one] at h
  · have h := h2.2.2
    rwa [map_mul, hv', mul_one] at h

theorem aux_eq_lem_660 {K : Type} [Field K] {G G' A A' B B' p p' g l σ : K} (hG : G ≠ 0) (hp : p ≠ 0)
    (hp' : p' ≠ 0) (hg : g ≠ 0) (h1 : σ = G * (A * (p / g) + A' * (p' / -g)))
    (h2 : σ = G' * (B * (p' / -g) + B' * (p / g))) :
    (G' * (B * (p' / -g) * (l + g / (p * p')) + B' * (p / g) * l) -
        G * (A * (p / g) * l + A' * (p' / -g) * (l + g / (p * p')))) / G = (A' - G' / G * B) / p ∧
      (A' - G' / G * B) / p * p = A' - G' / G * B ∧ (A' - G' / G * B) / p * p' = A - G' / G * B' := by
  have e : G * (A * p - A' * p') = G' * (B' * p - B * p') := by
    have h := h1.symm.trans h2
    field_simp at h
    linear_combination h
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination (-(l * p)) * e
  · field_simp
  · field_simp
    linear_combination (-1 : K) * e

def aux_decl_450 {ρ : ℕ} {S : AuxNs5357 L} (X : Frame Ω F) (M : AuxStruct121 Ω F S) (P : Finset S.aux_sym_10325)
    (lam : S.aux_sym_10325 → Fin ρ → F) (G a a' : S.aux_sym_10325 → F) (j : Fin ρ) (β : S.aux_sym_10325) : F :=
  G β * (a β * (aux_sym_4166 M P β / M.gen X β) * lam β j +
    a' β * (aux_sym_4166 M P (S.aux_sym_2786 β) / M.gen X (S.aux_sym_2786 β)) * lam (S.aux_sym_2786 β) j)

omit [Algebra L Ω] in
theorem aux_le_lem_10450 {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} {G : S.aux_sym_10325 → F} (hG : AuxStruct59 M G) (β : S.aux_sym_10325) :
    M.v β.1 (G β) ≤ nnrealISupDef M G β.1 :=
  le_ciSup (f := fun P => M.v β.1 (G ⟨β.1, P⟩))
    ⟨M.v β.1 (G β), by rintro _ ⟨P', rfl⟩; exact (hG.size β.1 P' β.2).le⟩ β.2

end AuxNs2708

open AuxNs2708 in
theorem aux_sym_6800 : auxDef_12829 := by
  intro k aux_sym_3262 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w₀ io hP hA f lam hF n G hG σ a a' hσ
  have hpre := hP.model.pre
  have hC := k.aux_sym_5632
  have h_step_46992 := k.loc.coord L Ω F t hB E.X b S M hpre
  have h_step_41784 := k.loc.fld_450 L Ω F t hB E.X b S M hpre
  have h_step_22058 := k.loc.aux_sym_1281 L Ω F t hB E.X b S M hpre
  have hSp := k.loc.split L Ω F t hB E.X b S M hpre
  have hgen : ∀ β, M.gen E.X β ≠ 0 := fun β h0 => by
    have h := (h_step_22058 β).2.1
    simp [AuxStruct121.aux_sym_4658, h0] at h
  have h_step_1583 : AuxNs6177 M G ∅ :=
    ⟨fun β _ h => by simp at h, fun i hi => by simp at hi, fun i _ => by have := hG.deg i; omega⟩
  have hxx : ∀ β, M.v β.1 (aux_sym_4166 M P β) ≤ 1 := fun β => by
    unfold aux_sym_4166
    split_ifs
    · exact (hpre.par β).1.2.1
    · simp
  have hxo : ∀ β, M.v β.1 (aux_sym_4166 M P (S.aux_sym_2786 β)) ≤ 1 := fun β => by
    unfold aux_sym_4166
    split_ifs
    · have h := (hpre.par (S.aux_sym_2786 β)).1.2.2
      rwa [S.aux_sym_5386] at h
    · simp
  have key : ∀ j, ∃ φ : F, ∀ β, (φ - aux_decl_450 E.X M P lam G a a' j β) / G β ∈ M.AuxStruct4 β := by
    intro j
    refine aux_sym_3262.aux_sym_2895 L Ω F t hB E.X b S M hpre G ∅ hG.aux_sym_1281 h_step_1583 (aux_decl_450 E.X M P lam G a a' j) ?_ ?_ ?_
    ·
      intro β
      obtain ⟨h_step_34401, h_step_10918, h_step_17872⟩ := hσ β
      obtain ⟨h_step_1106, h_step_29411, h_step_7369⟩ := hσ (S.aux_sym_2786 β)
      rw [S.aux_sym_5386] at h_step_7369
      rw [aux_lem_29337] at h_step_1106 h_step_29411
      obtain ⟨R, hR⟩ := (hSp β).1
      have aux_sym_1768 : ∀ z, z ∈ M.AuxStruct4 β ↔ z ∈ R := fun z => by rw [← hR]; rfl
      have h_step_40805 := hF.aux_sym_1727 β j
      unfold aux_decl_450
      rw [S.aux_sym_5386]
      by_cases hc : (β ∈ P ∨ S.aux_sym_2786 β ∈ P) ∧ j = io β
      · rw [ite_eq_left hc] at h_step_40805
        have hn : β ∈ S.aux_decl_114 := hc.1.elim (fun h => hP.sub h) fun h => by
          have h' := aux_sym_1375 (hP.sub h)
          rwa [S.aux_sym_5386] at h'
        have hx : aux_sym_4166 M P β = M.par β := ite_eq_left hc.1
        have hy : aux_sym_4166 M P (S.aux_sym_2786 β) = M.par (S.aux_sym_2786 β) := ite_eq_left (by rw [S.aux_sym_5386]; exact hc.1.symm)
        obtain ⟨c, hc0, -, hpp⟩ := (hpre.par β).2.2 hn
        have hpq : M.par β * M.par (S.aux_sym_2786 β) ≠ 0 := by rw [hpp]; exact (map_ne_zero _).2 hc0
        rw [hx, hy, (h_step_41784 β hn).1] at h_step_17872 h_step_7369
        obtain ⟨e1, e2, aux_sym_7858⟩ := aux_eq_lem_660 (l := lam β j) (hG.aux_sym_1281.ne β) (left_ne_zero_of_mul hpq)
          (right_ne_zero_of_mul hpq) (hgen β) h_step_17872 h_step_7369
        rw [h_step_40805, hx, hy, (h_step_41784 β hn).1, e1]
        have hu : G (S.aux_sym_2786 β) / G β ∈ R := (aux_sym_1768 _).1 (hG.aux_sym_1281.aux_sym_2786 β)
        refine mem_of_alg_hom_lem_29 hC (hpre.par β).1 (by rw [← aux_lem_29337]; exact (hpre.par (S.aux_sym_2786 β)).1) hpp hc0
          (h_step_46992 β).2.2.1 (h_step_46992 (S.aux_sym_2786 β)).2.2.1 ?_ ?_
        · rw [e2, aux_sym_1768]
          exact R.sub_mem ((aux_sym_1768 _).1 h_step_10918) (R.mul_mem hu ((aux_sym_1768 _).1 h_step_1106))
        · rw [aux_sym_7858, aux_sym_1768]
          exact R.sub_mem ((aux_sym_1768 _).1 h_step_34401) (R.mul_mem hu ((aux_sym_1768 _).1 h_step_29411))
      · rw [ite_eq_right hc, add_zero] at h_step_40805
        rw [h_step_40805]
        have e : G (S.aux_sym_2786 β) * (a (S.aux_sym_2786 β) * (aux_sym_4166 M P (S.aux_sym_2786 β) / M.gen E.X (S.aux_sym_2786 β)) * lam β j +
            a' (S.aux_sym_2786 β) * (aux_sym_4166 M P β / M.gen E.X β) * lam β j) -
            G β * (a β * (aux_sym_4166 M P β / M.gen E.X β) * lam β j +
              a' β * (aux_sym_4166 M P (S.aux_sym_2786 β) / M.gen E.X (S.aux_sym_2786 β)) * lam β j) = 0 := by
          linear_combination lam β j * h_step_17872 - lam β j * h_step_7369
        rw [e, zero_div, aux_sym_1768]
        exact R.zero_mem
    ·
      have second : ∀ β, M.v β.1 (aux_sym_4166 M P (S.aux_sym_2786 β) * ((lam (S.aux_sym_2786 β) j - f j) / M.gen E.X (S.aux_sym_2786 β))) ≤ 1 := by
        intro β
        by_cases hn : β ∈ S.aux_decl_114
        · have h_step_40805 := hF.aux_sym_1727 β j
          rw [(h_step_41784 β hn).1]
          by_cases hc : (β ∈ P ∨ S.aux_sym_2786 β ∈ P) ∧ j = io β
          · rw [ite_eq_left hc] at h_step_40805
            have hy : aux_sym_4166 M P (S.aux_sym_2786 β) = M.par (S.aux_sym_2786 β) := ite_eq_left (by rw [S.aux_sym_5386]; exact hc.1.symm)
            obtain ⟨c, hc0, -, hpp⟩ := (hpre.par β).2.2 hn
            have hpq : M.par β * M.par (S.aux_sym_2786 β) ≠ 0 := by rw [hpp]; exact (map_ne_zero _).2 hc0
            have hp := left_ne_zero_of_mul hpq
            have hp' := right_ne_zero_of_mul hpq
            have hg := hgen β
            have e : aux_sym_4166 M P (S.aux_sym_2786 β) * ((lam (S.aux_sym_2786 β) j - f j) / -M.gen E.X β) =
                -(aux_sym_4166 M P (S.aux_sym_2786 β) * ((lam β j - f j) / M.gen E.X β)) - (M.par β)⁻¹ := by
              rw [h_step_40805, hy]
              field_simp
              ring
            rw [e]
            refine ((M.v _).map_sub _ _).trans (max_le ?_ ?_)
            · rw [Valuation.map_neg, map_mul]
              exact mul_le_one' (hxo β) (hF.aux_sym_3679 β j)
            · rw [map_inv₀, (h_step_46992 β).2.2.1, inv_one]
          · rw [ite_eq_right hc, add_zero] at h_step_40805
            rw [h_step_40805, div_neg, mul_neg, Valuation.map_neg, map_mul]
            exact mul_le_one' (hxo β) (hF.aux_sym_3679 β j)
        · have ho : S.aux_sym_2786 β = β := by
            by_contra h
            exact hn ((aux_iff_lem_1779 β).2 h)
          have h := hxo β
          rw [ho] at h ⊢
          rw [map_mul]
          exact mul_le_one' h (hF.aux_sym_3679 β j)
      have hb : ∀ β, M.v β.1 (aux_decl_450 E.X M P lam G a a' j β - σ * f j) ≤ nnrealISupDef M G β.1 := by
        intro β
        obtain ⟨h_step_34401, h_step_10918, h_step_17872⟩ := hσ β
        have e : aux_decl_450 E.X M P lam G a a' j β - σ * f j = G β * (a β * aux_sym_4166 M P β *
            ((lam β j - f j) / M.gen E.X β) + a' β * (aux_sym_4166 M P (S.aux_sym_2786 β) *
              ((lam (S.aux_sym_2786 β) j - f j) / M.gen E.X (S.aux_sym_2786 β)))) := by
          rw [h_step_17872]
          unfold aux_decl_450
          ring
        rw [e, map_mul]
        refine mul_le_of_le_of_le_one (aux_le_lem_10450 hG.aux_sym_1281 β) (((M.v _).map_add _ _).trans (max_le ?_ ?_))
        · rw [map_mul, map_mul]
          exact mul_le_one' (mul_le_one' h_step_34401.2.1 (hxx β)) (hF.aux_sym_3679 β j)
        · rw [map_mul]
          exact mul_le_one' h_step_10918.2.1 (second β)
      intro i P₁ P₂
      have e : aux_decl_450 E.X M P lam G a a' j ⟨i, P₁⟩ - aux_decl_450 E.X M P lam G a a' j ⟨i, P₂⟩ =
          (aux_decl_450 E.X M P lam G a a' j ⟨i, P₁⟩ - σ * f j) -
            (aux_decl_450 E.X M P lam G a a' j ⟨i, P₂⟩ - σ * f j) := by ring
      rw [e]
      exact ((M.v i).map_sub _ _).trans (max_le (hb ⟨i, P₁⟩) (hb ⟨i, P₂⟩))
    ·
      have hfin : ({x : aux_sym_9762 Ω F | x.aux_sym_61 (G (M.sp x)) ≠ 0} ∪
          ({x | E.X.K x ≠ 0} ∪ {x | ¬x.aux_decl_218 0 (E.h j)})).Finite := by
        refine hG.aux_sym_1281.fin.union (E.X.K.hasFiniteSupport.union ?_)
        by_cases h0 : E.h j = 0
        · exact Set.finite_empty.subset fun x hx => hx (Or.inl h0)
        · exact (hC.fld_2726 Ω F _ h0).subset fun x hx hx0 => hx (Or.inr (by omega))
      refine hfin.subset fun x hx => ?_
      by_contra h_step_21078
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h_step_21078
      obtain ⟨h_step_41509, hK0, aux_sym_8602⟩ := h_step_21078
      apply hx
      have h_step_18509 : M.Over x (M.sp x) := Or.inl rfl
      have h_step_44758 : M.Over x (S.aux_sym_2786 (M.sp x)) := Or.inr (S.aux_sym_5386 _).symm
      have toR : ∀ {z : F} {β'}, z ∈ M.AuxStruct4 β' → M.Over x β' → z ∈ x.R :=
        fun hz h => (hC.aux_sym_1768 Ω F x _).2 (hz.1 x h)
      have h_step_50194 : ∀ {z : F}, x.aux_sym_61 z = 0 → z⁻¹ ∈ x.R := fun {z} hz => by
        by_cases h0 : z = 0
        · rw [h0, inv_zero]
          exact x.R.zero_mem
        · refine (hC.aux_sym_1768 Ω F x _).2 (Or.inr ?_)
          rw [x.aux_eq_lem_15486 hC.aux_sym_7194 h0, hz]
          rfl
      have h_step_54421 : G (M.sp x) ∈ x.R := (hC.aux_sym_1768 Ω F x _).2 (Or.inr h_step_41509.ge)
      have h_step_10149 : E.aux_sym_260 x.R j ∈ x.R := by
        unfold Ext.aux_sym_260
        split_ifs
        · exact x.R.zero_mem
        · exact (hC.aux_sym_1768 Ω F x _).2 aux_sym_8602
      have h_step_387 : ∀ β', M.Over x β' → aux_sym_4166 M P β' ∈ x.R := fun β' h => by
        unfold aux_sym_4166
        split_ifs
        · exact toR (hpre.par β').1 h
        · exact x.R.one_mem
      have h_step_49895 : ∀ β', M.Over x β' → lam β' j / M.gen E.X β' ∈ x.R := fun β' h => by
        have e : lam β' j / M.gen E.X β' = E.aux_sym_260 x.R j * (M.gen E.X β')⁻¹ -
            (E.aux_sym_260 x.R j - lam β' j) / M.gen E.X β' := by ring
        rw [e]
        exact sub_mem (mul_mem h_step_10149 (h_step_50194 (by rw [(h_step_22058 β').1 x h]; exact hK0)))
          ((hC.aux_sym_1768 Ω F x _).2 (hF.reg β' x h j))
      have e : aux_decl_450 E.X M P lam G a a' j (M.sp x) = G (M.sp x) * (a (M.sp x) * aux_sym_4166 M P (M.sp x) *
          (lam (M.sp x) j / M.gen E.X (M.sp x)) + a' (M.sp x) * aux_sym_4166 M P (S.aux_sym_2786 (M.sp x)) *
            (lam (S.aux_sym_2786 (M.sp x)) j / M.gen E.X (S.aux_sym_2786 (M.sp x)))) := by
        unfold aux_decl_450
        ring
      rw [e]
      exact (hC.aux_sym_1768 Ω F x _).1 (mul_mem h_step_54421 (add_mem
        (mul_mem (mul_mem (toR (hσ _).1 h_step_18509) (h_step_387 _ h_step_18509)) (h_step_49895 _ h_step_18509))
        (mul_mem (mul_mem (toR (hσ _).2.1 h_step_18509) (h_step_387 _ h_step_44758)) (h_step_49895 _ h_step_44758))))
  choose φ hφ using key
  refine ⟨φ, fun β => ⟨fun j => (φ j - aux_decl_450 E.X M P lam G a a' j β) / G β, fun j => hφ j β, ?_⟩⟩
  have h_step_20148 := hG.aux_sym_1281.ne β
  refine Prod.ext (funext fun j => ?_) ?_
  · simp only [aux_sym_10943, aux_decl_450, Prod.smul_mk, Prod.fst_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Prod.smul_fst]
    field_simp
    ring
  · simp only [aux_sym_10943, Prod.smul_mk, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [(hσ β).2.2]
    ring

end aux_sym_5167.AuxNs6225.AuxNs18
