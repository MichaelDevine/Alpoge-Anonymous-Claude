import Proofs.Matrix.MatrixSubmoduleLinearMapEq17
import Proofs.General.AuxModule72

namespace aux_sym_5167.AuxNs6291.AuxNs105

open Module AuxNs253
open scoped Classical NNReal

set_option linter.unusedVariables false

theorem aux_lem_122 : auxDef_266 := aux_lem_32341 aux_lem_17126 (aux_lem_8486 aux_lem_17126) aux_lem_32895

theorem aux_decl_826 : AuxNs265 := aux_decl_783 aux_lem_32895 aux_lem_122

theorem aux_sym_365 : auxDef_11051 := aux_sym_4768 aux_lem_32895 aux_lem_122 aux_decl_826 (aux_lem_23426 aux_lem_17126 aux_lem_32895 aux_lem_24503)

def derivationSubmoduleFinsetDef : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ d (D₀ : Finset (aux_sym_9762 Ω F))
  (ρ : S.aux_sym_10325 → L), auxDef_14007 b d → Flat L b d → (∀ β ∈ S.aux_decl_114, ∃ c, algHomDef_222 M β c ∧ aux_sym_7087 b (d c / c) (ρ β)) →
    ∃ (a : Derivation ℤ F F) (D : Finset (aux_sym_9762 Ω F)) (N : ℕ) (σ : L), AuxNs1031 d a ∧ D.Nonempty ∧ Disjoint D₀ D ∧
      AuxNs1001 a D (aux_sym_5619 M) N ∧ ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F), Submodule.span Ω (Set.range q) = X.R n 0 →
        AuxNs3290 b (aux_sym_5384 X n b) q → ∃ τ, derivationFinsetDef X n a D (aux_sym_5619 M) N q τ ∧
          aux_sym_7087 b (4 * τ) ((auxDef_1844 n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.aux_decl_114, ρ β)

def auxDef_12802 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ n ≥ (1 : ℤ), ∀ (r r' : ℕ) (e : Fin r → F)
  (e' : Fin r' → F), submoduleLinIndepDef Ω e (C.X.R n 0) → submoduleLinIndepDef Ω e' (C.X.R 2 0) → ∃ τ : Ω, ∀ (b : aux_sym_3292 L t) (S : AuxNs5357 L)
    (M : AuxStruct121 Ω F S), AuxNs6188 C.X b.1 M → S.auxDef_3918 → ∃ ρ : ℚ, algHomDef_189 b τ ρ ∧
      (ρ : ℝ) = 13 * aux_sym_6360 (aux_sym_10069 Ω (C.ν n b) e) - auxDef_1844 n * aux_sym_6360 (aux_sym_10069 Ω (C.ν 2 b) e') +
        (13 * (n * (n - 1) / 2 : ℝ) - auxDef_1844 n) * M.aux_sym_134

theorem aux_lem_13122 (cl : AuxNs2638) (ad : ValuationNormNnrealStruct) (aux_sym_2765 : AuxNs5595) (aux_sym_6762 : AuxNs5246) (rr : finrankSumDef_3) (aux_sym_4565 : finsuppDef_21) :
    derivationSubmoduleFinsetDef := by
  have co := aux_lem_9319 cl
  have la := aux_lem_10099 cl
  have lo := aux_lem_13579 cl co la
  have aux_sym_1168 := aux_lem_3423 cl ad aux_sym_2765 aux_sym_6762
  have rc := aux_lem_32260 cl aux_sym_2765 aux_sym_6762 co aux_sym_1168
  have aux_sym_3555 := aux_lem_27264 cl aux_sym_2765 aux_sym_6762 la aux_sym_1168
  have aux_sym_8801 := aux_lem_5371 cl aux_sym_2765 co lo aux_sym_1168 rc aux_sym_3555
  have aux_sym_3428 := aux_lem_1244 cl co la lo aux_sym_1168 rc aux_sym_8801 (aux_lem_20027 ad) (aux_lem_9028 cl aux_sym_2765 aux_sym_6762 rr co la lo aux_sym_1168 rc)
  have aux_sym_638 := aux_lem_18359 cl aux_sym_6762 co lo aux_sym_1168 rc aux_sym_3555 aux_sym_8801
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB d D₀ ρ hd hf hρ
  obtain ⟨-, uniq, alg, -, -, -, -, -, -, mk⟩ := aux_sym_1168 L Ω F t ht hg X b S M hM
  obtain ⟨D, hD, hdis⟩ := mk D₀
  obtain ⟨a, N, ha⟩ := aux_sym_3428 L Ω F t ht hg X b S M hM d D hd hD
  obtain ⟨hp, -, hn⟩ := aux_sym_8801 L Ω F t ht hg X b S M hM d a D N ha hf
  obtain ⟨σ, hσ⟩ := sum_eq_of_finset_lem_17 aux_lem_17126 aux_lem_32895 aux_lem_122 aux_decl_826 cl aux_sym_2765 co la aux_sym_365
    (aux_lem_21544 (aux_lem_12068 cl co la lo)) (aux_lem_30047 cl aux_sym_2765) S hD hp
  obtain ⟨i⟩ := S.pos
  obtain ⟨x, hx, -⟩ := hD.2.2 i
  refine ⟨a, D, N, 2 * σ, ha.lift, ⟨x, hx⟩, hdis, ha.aux_sym_889, fun n hn2 r q hq hon => ?_⟩
  have ex : ∃ (e : aux_sym_9762 Ω F → ℕ → F) (τ : Ω), (∀ x ∈ D, aux_sym_7951 X n x (aux_sym_5619 M x) (e x) ∧ ∀ j i, M.aux_sym_4658 X n i (e x j) ≤ 1) ∧
      derivationFinsetDef_7 X n a D (aux_sym_5619 M) N e q τ ∧ (∀ y ∈ S.aux_sym_4509 n 0, ∃ q ∈ X.R n 0, aux_sym_5384 X n b.1 q ≤ 1 ∧ M.aux_sym_8801 X n q = y) ∧
      ((∀ x ∈ D, finsuppDef_40 S n (M.sp x) (auxDef_12100 M) fun j => M.aux_sym_8801 X n (e x j)) ∨ n = 1 ∧ ∀ x ∈ D, ∀ j β i,
        auxDef_5497 S 1 (auxDef_12100 M) β (aux_sym_6568 i) (M.aux_sym_8801 X n (e x (j + 1))) = if M.sp x = β ∧ j + 1 = i then 1 else 0) := by
    rcases hn2.eq_or_lt with rfl | h2
    · have io := aux_lem_23691 cl aux_sym_2765 aux_sym_6762 co rc aux_sym_4565 L Ω F t ht hg X b S M hM
      choose! e he using fun x hx => (io x (hD.2.1 x hx)).2
      obtain ⟨τ, hτ⟩ := exists_of_derivation_submodule_lem X cl co la lo ha.lift ha.aux_sym_889 (fun x hx => (he x hx).1) hq
      exact ⟨e, τ, fun x hx => ⟨(he x hx).1, (he x hx).2.1⟩, hτ, (io x (hD.2.1 x hx)).1,
        Or.inr ⟨rfl, fun x hx => (he x hx).2.2⟩⟩
    · choose! e he using fun x hx => aux_lem_856 cl aux_sym_2765 aux_sym_6762 rr co aux_sym_1168 rc L Ω F t ht hg X b S M hM hB n h2 x (hD.2.1 x hx)
      obtain ⟨τ, hτ⟩ := (aux_lem_673 cl co lo Ω F X n).2 d a D _ N e r q ha.lift ha.aux_sym_889 (fun x hx => (he x hx).1) hq
      exact ⟨e, τ, fun x hx => ⟨fun j => ⟨((he x hx).1 j).1, Or.inr ((he x hx).1 j).2⟩, (he x hx).2.1⟩, hτ,
        aux_sym_2765.aux_sym_1139 L Ω F t ht hg X b S M hM hB n h2, Or.inl fun x hx => (he x hx).2.2⟩
  obtain ⟨e, τ, he, hτ, on, sp⟩ := ex
  obtain ⟨l, hl, hs⟩ := aux_sym_638 L Ω F t ht hg X b S M hM d a D N ha hf n hn2 e r q τ
    (fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩) hon he hτ
  have h2 := hσ n hn2 _ r _ l (submodule_le_lem_11 aux_sym_6762 aux_sym_1168 L Ω F t ht hg X b S M hM n hn2 on r q hq hon) sp hs
  refine ⟨τ, ⟨e, fun x hx => (he x hx).1, hτ⟩, ?_⟩
  have h3 : ∑ β ∈ S.aux_decl_114, ρ β = 2 * ∑ β ∈ S.aux_decl_114, aux_sym_10202 S (derivationDef_133 M a) (auxDef_12100 M) β := by
    have : ∑ β ∈ S.aux_decl_114, aux_sym_10202 S (derivationDef_133 M a) (auxDef_12100 M) (S.aux_sym_2786 β) = ∑ β ∈ S.aux_decl_114, aux_sym_10202 S (derivationDef_133 M a) (auxDef_12100 M) β := by
      have mem : ∀ β ∈ S.aux_decl_114, S.aux_sym_2786 β ∈ S.aux_decl_114 := fun β hβ => by
        simp only [AuxNs5357.aux_decl_114, Set.Finite.mem_toFinset, Set.mem_setOf_eq, S.aux_sym_5386] at hβ ⊢
        exact hβ.symm
      exact Finset.sum_nbij' S.aux_sym_2786 S.aux_sym_2786 mem mem (fun β _ => S.aux_sym_5386 β) (fun β _ => S.aux_sym_5386 β) fun _ _ => rfl
    rw [two_mul]
    nth_rewrite 2 [← this]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β hβ => ?_
    obtain ⟨c, hc, hc'⟩ := hρ β hβ
    exact uniq _ _ _ hc' (hn β hβ c hc)
  have h4 := (alg _ _ _ _ (alg _ _ _ _ hl hl).1 (alg _ _ _ _ hl hl).1).1
  convert h4 using 1
  · ring
  · rw [h3]
    linear_combination -2 * h2

theorem aux_lem_16005 (cl : AuxNs2638) (ad : ValuationNormNnrealStruct) (aux_sym_2765 : AuxNs5595) (bu : submoduleLinIndepDef_2) (aux_sym_8407 : auxDef_12398)
    (lt : derivationSubmoduleFinsetDef) : auxDef_12802 := by
  have co := aux_lem_9319 cl
  have la := aux_lem_10099 cl
  have lo := aux_lem_13579 cl co la
  have aux_sym_7413 := aux_lem_673 cl co lo
  have cp := aux_lem_8930 cl co la (aux_lem_7980 cl co lo)
    (aux_lem_12368 aux_lem_17126 aux_lem_32895 aux_lem_122 aux_decl_826 cl co la aux_sym_365 (aux_lem_12068 cl co la lo))
  have aux_sym_8370 := aux_lem_4747 cl co aux_lem_33240
  have al := aux_lem_1170 cl (aux_lem_3090 cl ad)
  intro L Ω F _ _ _ _ _ _ t ht hg C n hn r r' e e' he aux_sym_7719
  have := ht.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  obtain ⟨d, h_step_40507, hd⟩ := al L Ω t ht
  obtain ⟨a₀, ⟨ha₀, -⟩, -⟩ := (la Ω F C.X).1 d 0
  obtain ⟨D₀, N₀, hp₀⟩ := (lo Ω F C.X d a₀ ha₀).1
  have ex : ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (e : Fin r → F), submoduleLinIndepDef Ω e (C.X.R n 0) →
      ∃ τ, derivationFinsetDef C.X n a₀ D₀ (fun P => P.aux_sym_350) N₀ e τ := fun n hn r e he => by
    rcases hn.eq_or_lt with rfl | hn
    · choose p hp using fun P : aux_sym_9762 Ω F => aux_exists_lem_423 C.X cl co (P.aux_eq_lem_12895 cl.fld_1474)
      exact (exists_of_derivation_submodule_lem C.X cl co la lo ha₀ hp₀ (fun P _ => hp P) he.2).imp fun τ hτ => ⟨p, fun P _ => hp P, hτ⟩
    choose p hp using fun P : aux_sym_9762 Ω F => (aux_sym_7413 Ω F C.X n).1 hg hn P _ (P.aux_eq_lem_12895 cl.fld_1474)
    obtain ⟨τ, hτ⟩ := (aux_sym_7413 Ω F C.X n).2 d a₀ D₀ _ N₀ p r e ha₀ hp₀ (fun P _ => hp P) he.2
    exact ⟨τ, p, fun P _ j => ⟨(hp P j).1, Or.inr (hp P j).2⟩, hτ⟩
  obtain ⟨τ, hτ⟩ := ex n hn r e he
  obtain ⟨τ', hτ'⟩ := ex 2 one_le_two r' e' aux_sym_7719
  refine ⟨13 * τ - auxDef_1844 n * τ', fun b S M hM hB => ?_⟩
  obtain ⟨u, aux_sym_5417, aux_sym_8683, hres⟩ := hd b
  have wd : ∀ β, ∃ ρ : ℚ, β ∈ S.aux_decl_114 → M.aux_sym_272 β = ρ ∧ ∃ c, algHomDef_222 M β c ∧ aux_sym_7087 b.1 ((u • d) c / c) (ρ : L) := by
    intro β
    by_cases hβ : β ∈ S.aux_decl_114
    · obtain ⟨c, c0, -, hc⟩ := (hM.par β).2.2 hβ
      obtain ⟨ρ, h1, h2⟩ := aux_sym_8683 c c0
      refine ⟨ρ, fun _ => ⟨?_, c, hc, by simpa [aux_sym_7087] using h2⟩⟩
      have h3 := (aux_sym_2765.coord L Ω F t ht C.X b S M hM.pre (S.aux_sym_2786 β)).2.2.1
      rw [← h1, ← hM.ext (S.aux_sym_2786 β).1, ← hc, map_mul, h3, mul_one, AuxStruct121.aux_sym_272]
    · exact ⟨0, fun h => absurd h hβ⟩
  choose ρ hρ using wd
  obtain ⟨a, D, N, σ, ha, aux_sym_8036, hdis, hp, hl⟩ := lt L Ω F t ht hg C.X b S M hM hB (u • d) D₀ (fun β => ρ β) aux_sym_5417
    (fun c => by simp [h_step_40507]) fun β hβ => (hρ β hβ).2
  obtain ⟨σ', hσ⟩ := cp Ω F C.X d u a₀ a D₀ D _ _ N₀ N ha₀ ha hp₀ hp hdis aux_sym_8036
  have small : ∀ (m : ℚ) (x : Ω), b.1 x < 1 → b.1 (m * x) < 1 := fun m x hx => by
    have := b.alg_hom_le_lem (m : L)
    rw [map_ratCast] at this
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right this (by simp) hx
  have key : ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (e : Fin r → F) τ, submoduleLinIndepDef Ω e (C.X.R n 0) →
      derivationFinsetDef C.X n a₀ D₀ (fun P => P.aux_sym_350) N₀ e τ → ∃ κ : ℚ, aux_sym_6360 (aux_sym_10069 Ω (C.ν n b) e) = κ ∧
        b.1 (4 * (u * τ - κ) + auxDef_1844 n * (4 * σ' - algebraMap L Ω σ) - n * (n - 1) * (∑ β ∈ S.aux_decl_114, ρ β : ℚ)) < 1 := by
    intro n hn r e τ he hτ
    obtain ⟨q, g, hq, hon, hg0, rfl⟩ := ValuationDerivationNs17.change (hn.eq_or_lt.elim (fun h => h ▸ (aux_sym_8407 L Ω F t ht hg C).1 b)
      fun h => (bu L Ω F t ht hg C n h).1.1 b : AuxNs420 b.1 (C.ν n b) (C.X.R n 0)) he
    obtain ⟨τ₁, h1, h2⟩ := hl n hn r q hq hon
    have h3 := hσ n (by omega) r _ _ _ he hτ (aux_sym_8370 Ω F C.X (u • d) a D _ N n r q g τ₁ ha (fun P hP => (hp.1 P hP).1)
      (fun i => hq ▸ Submodule.subset_span ⟨i, rfl⟩) hg0 h1)
    obtain ⟨κ, h4, h5⟩ := aux_sym_8683 _ hg0
    refine ⟨κ, by rw [(ad.norm Ω F F b.1).aux_sym_3275 _ _ _ _ hon, h4], ?_⟩
    convert b.1.map_add_lt h2 (small 4 _ h5) using 2
    simp only [Derivation.smul_apply, smul_eq_mul] at h3
    simp only [map_add, map_mul, map_sum, map_intCast, map_ratCast]
    push_cast
    linear_combination -4 * h3
  obtain ⟨κ, aux_sym_5336, aux_sym_5555⟩ := key n hn r e τ he hτ
  obtain ⟨κ', k1', aux_sym_1630⟩ := key 2 one_le_two r' e' τ' aux_sym_7719 hτ'
  refine ⟨13 * κ - auxDef_1844 n * κ' + (13 * (n * (n - 1) / 2) - auxDef_1844 n) * ((∑ β ∈ S.aux_decl_114, ρ β) / 2), hres _ _ ?_, ?_⟩
  · convert b.1.map_sub_lt (small (13 / 4) _ aux_sym_5555) (small (auxDef_1844 n / 4) _ aux_sym_1630) using 2
    have : auxDef_1844 2 = 13 := by decide
    rw [this]
    push_cast
    ring
  · rw [aux_sym_5336, k1', AuxStruct121.aux_sym_134, Finset.sum_congr rfl fun β hβ => (hρ β hβ).1]
    push_cast
    ring

theorem aux_lem_30230 (cl : AuxNs2638) (ad : ValuationNormNnrealStruct) (aux_sym_2765 : AuxNs5595) (aux_sym_6762 : AuxNs5246) (rr : finrankSumDef_3) (bu : submoduleLinIndepDef_2)
    (aux_sym_10448 : auxDef_483) (mu : auxDef_13941) (aux_sym_4565 : finsuppDef_21) (aux_sym_8407 : auxDef_12398) : auxDef_12150 := by
  intro L Ω F _ _ _ _ _ _ t ht hg C
  have m := ad.mean L Ω t ht
  have dl := ad.degree L Ω t ht F F F
  obtain ⟨sd, del, aux_sym_2417⟩ := mu L Ω F t ht hg C
  obtain ⟨a2, -, ⟨r', e', s2, aux_sym_4725, -⟩, -⟩ := bu L Ω F t ht hg C 2 le_rfl
  obtain ⟨v2, d2, -⟩ := dl.basis (C.ν 2) r' e' (s2 ▸ a2) aux_sym_4725
  have a1 := aux_sym_8407 L Ω F t ht hg C
  have : Module.Finite Ω (Submodule.span Ω (C.X.R 1 0 : Set F)) := by
    rw [Submodule.span_eq]
    exact cl.fld_1753 _ _ _
  obtain ⟨e, -, s1, aux_sym_7635⟩ := Submodule.exists_fun_fin_finrank_span_eq Ω (C.X.R 1 0 : Set F)
  replace s1 := s1.trans (Submodule.span_eq _)
  obtain ⟨v1, d1, -⟩ := dl.basis (C.ν 1) _ e (s1.symm ▸ a1) aux_sym_7635
  obtain ⟨τ, hτ⟩ := aux_lem_16005 cl ad aux_sym_2765 bu aux_sym_8407 (aux_lem_13122 cl ad aux_sym_2765 aux_sym_6762 rr aux_sym_4565) L Ω F t ht hg C 1 le_rfl _ r' e e'
    ⟨aux_sym_7635, s1⟩ ⟨aux_sym_4725, s2⟩
  choose S M hM hB _ using aux_sym_10448 L Ω F t ht hg C
  choose φ h1 h2 using fun b => hτ b (S b) (M b) (hM b) (hB b)
  obtain ⟨-, aux_sym_2891, aux_sym_5495⟩ := aux_lem_24781 cl ad L Ω t ht τ φ h1
  have e1 : (13 : ℝ) • (fun b => aux_sym_6360 (aux_sym_10069 Ω (C.ν 1 b) e)) =
      (fun b => (φ b : ℝ)) + ((fun b => aux_sym_6360 (aux_sym_10069 Ω (C.ν 2 b) e')) + fun b : aux_sym_3292 L t => delta L C.X b.1) := by
    funext b
    simp [h2, del b _ _ (hM b) (hB b), auxDef_1844]
    ring
  have e2 := m.fld_1035.smul 13 _ v1
  rw [e1, m.fld_1035.add _ (_ + _) aux_sym_2891 (m.map₂ (· + ·) _ _ (by simp) v2 sd), m.fld_1035.add _ _ v2 sd, aux_sym_5495, ← d1, ← d2, s1,
    s2] at e2
  have aux_sym_7858 : aux_sym_2348 (C.ν 1) (C.X.R 1 0) = C.la := by
    rw [AuxNs409.la, AuxNs409.aux_decl_190]
    linarith
  refine ⟨a1, aux_sym_7858, fun n hn => ?_⟩
  rcases hn.eq_or_lt with rfl | hn
  · simp
  · rw [aux_sym_2417 n hn, aux_sym_7858, AuxNs409.aux_sym_5702]
    ring

end aux_sym_5167.AuxNs6291.AuxNs105
