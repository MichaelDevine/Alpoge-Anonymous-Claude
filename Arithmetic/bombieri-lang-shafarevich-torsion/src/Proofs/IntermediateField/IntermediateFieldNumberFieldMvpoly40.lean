import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly51
import Proofs.MvPolynomial.MvpolyComplex4
import Proofs.MvPolynomial.MvpolyRingHomAlgHom20
import Proofs.NumberField.NumberFieldMvpolyIdealExists

set_option autoImplicit false
noncomputable section

open MvPolynomial NumberField aux_sym_4033 aux_sym_4033.aux_sym_7037 aux_sym_7646.E aux_sym_7646.B aux_sym_7646.C
open Filter hiding map

namespace aux_sym_7646.K.AuxStruct27

def aux_sym_207 (D : AuxStruct249) (k E : ℕ) : Prop := 0 < D.a ∧ D.n + 1 ≤ D.N → (∀ j, (D.G j).IsHomogeneous D.d) →
  (∀ e ≤ k, evalProdDef_2 (D.N - (D.n + 1)) D.d e D.G) → mvpolyEvalDef_6 k D.G → mvpolyEvalSumDef D.n D.d D.a D.e D.G →
  auxDef_13723 (aux_sym_6188 D.y) (D.N - (D.n + 1)) D.e D.G → ∃ p ≤ k, ∃ τ : Fin p → ℂ, optionDef_24 E k D.y τ ∧ optionEvalDef_3 D.n k D.G D.y τ

theorem all : AuxStruct259 → ringHomAlgHomDef_46 → auxDef_10461 → auxDef_5359 → auxDef_6560 → intermediateFieldEventuallyFilterDef → ringHomAlgHomComplexDef_4 → numberFieldRingHomDef_8 → E.AuxNs416 aux_sym_207 := by
  rintro o fb aux_sym_7356 ii aux_sym_6746 aux_sym_3081 bi aux_sym_1168 ⟨s, N, n, d, a, b, e, T, G, y, g⟩
  by_cases h1 : ∀ k, evalProdDef_2 (N - (n + 1)) d k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h1
    exact ⟨k, fun _ _ _ h => (hk (h k le_rfl)).elim⟩
  by_cases h2 : ∀ k, mvpolyEvalDef_6 k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h2
    exact ⟨k, fun _ _ _ _ h => (hk h).elim⟩
  by_cases h3 : (0 < a ∧ n + 1 ≤ N) ∧ (∀ j, (G j).IsHomogeneous d) ∧ mvpolyEvalSumDef n d a e G ∧ auxDef_13723 (aux_sym_6188 y) (N - (n + 1)) e G
  swap
  · exact ⟨0, fun _ p q _ _ r t => (h3 ⟨p, q, r, t⟩).elim⟩
  obtain ⟨⟨a0, hN⟩, hG, gt, rc⟩ := h3
  have aux_sym_10448 := (o.aux_sym_710 N d ℂ _ G hG _).2 h1
  have pr := (ii N d ℂ _ G hG _ aux_sym_10448).2 h2
  have fa : auxDef_2101 n d 0 0 G := ⟨hG, aux_sym_10448, 0, (o.fld_2000 N d ℂ _ G hG n 0 0 0 hN aux_sym_10448).1 ⟨fun _ _ => 1,
    fun _ _ => by simpa using isHomogeneous_one (Fin N) ℂ, fun x _ => ⟨⟨⟨n, hN⟩, Fin.elim0, by simp⟩,
      fun _ _ _ _ _ _ => by simp⟩⟩⟩
  obtain ⟨K, _, _, _, z, rfl, top⟩ := aux_sym_4033.aux_sym_7037.aux_sym_2359.gen y
  have sub : ∀ O : Set K, 0 ∈ O → (∀ i, z i ∈ O) → aux_sym_6188 (algebraMap K ℂ ∘ z) ⊆ algebraMap K ℂ '' O := fun O aux_sym_7933 l => by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨0, aux_sym_7933, map_zero _⟩, ⟨z i, l i, rfl⟩]
  obtain ⟨G₀, rfl, hG₀⟩ := aux_sym_10357.aux_decl_44 (algebraMap K ℂ) G
    (fun j α => Set.image_subset_range _ _ (sub Set.univ trivial (fun _ => trivial) ((rc.1 j).2 α))) hG
  obtain ⟨φ, hφ⟩ := aux_sym_10357.lift (K := K)
  have f₀ := aux_sym_10357.aux_sym_425 o.fld_2736 _ G₀ hG₀ fa
  obtain ⟨R, _, _, x, g₀, t₀, ge⟩ := o.fld_577 N n d K _ G₀ f₀ (aux_sym_10357.aux_sym_297 o.field o.gen φ _ (by rwa [aux_sym_10357.aux_sym_1749, hφ]))
  obtain ⟨pt, -, -, ex⟩ := o.fld_2073 N d K R _ G₀ x hG₀ g₀
  obtain ⟨R₁, _, _, j₁, l₁⟩ := (ex _ (algebraMap K (AlgebraicClosure K))).1
  obtain ⟨R₂, _, _, j₂, l₂⟩ := (ex ℂ (algebraMap K ℂ)).1
  obtain ⟨g₂, -, q₂⟩ := (ex ℂ _).2 R₂ j₂ ge l₂
  obtain ⟨w, hw⟩ := aux_sym_10357.aux_decl_19 (l₂.2.2.trans t₀)
  obtain ⟨D, hD⟩ := (o.aux_sym_7649 ℂ R₂ (o.fld_2073 N d ℂ R₂ _ _ _ hG g₂).2.1 (Fin n) w hw).1.exists
  obtain ⟨p, m, τ, π, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145⟩ := fb N n d K R R₁ _ _ z G₀ x j₁ top f₀ pt t₀ ge
    (q₂.1 (aux_sym_7356 N n d ℂ R₂ _ _ _ w D fa g₂ hD a e a0 gt)) l₁
  obtain ⟨M, f, aux_sym_1305, fr⟩ := aux_sym_6746 K p m {Set.range z} τ π (IntermediateField.fg_def.2 ⟨_, Set.finite_range z, top⟩)
    (Set.finite_singleton _) (fun T q => by rw [q]; exact ⟨Set.finite_range z, top⟩) aux_sym_7635 aux_sym_4725 fun O hO => by
      have h := aux_sym_6145 O hO
      rw [show {u | (∀ i, z i ∈ O) ∧ auxDef_3249 (N - (n + 1)) O G₀ → O.valuation u = 1} =
        {u | (∀ i, z i ∈ O) → O.valuation u = 1} from Set.ext fun u => ⟨fun k l => k ⟨l,
          (aux_sym_1168.1 N _ e K ℂ _ _ G₀).2 O _ (sub O O.zero_mem l) rc⟩, fun k l => k l.1⟩] at h
      simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using h
  have c1 := aux_sym_3081 _ K p M z τ f top aux_sym_7635 aux_sym_1305 fun O q => by
    simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O q
  have c2 := bi N n d p _ K R₁ _ φ z τ (aux_sym_10091 _ G₀) _ top (fun j => (hG₀ j).map _) ((ex _ _).2 R₁ j₁ ge l₁).1 (l₁.2.2.trans t₀) aux_sym_5959
  rw [aux_sym_10357.aux_sym_1749, ← Function.comp_assoc, ← Function.comp_assoc, ← RingHom.coe_comp, hφ] at c2
  obtain ⟨k, ⟨aux_sym_5336, aux_sym_5555⟩, aux_sym_3657⟩ := ((c1.and c2).and (eventually_ge_atTop p)).exists
  exact ⟨k, fun E _ _ _ _ _ _ => ⟨p, aux_sym_3657, _, ((o.transfer _ K ℂ _ E k p z).2 _).2 ⟨τ, rfl, aux_sym_5336 E⟩, aux_sym_5555⟩⟩


theorem aux_sym_3431 : AuxStruct259 → auxDef_12709 → auxDef_5359 → numberFieldFinrankLogDef_19 → numberFieldFinrankRingHomDef_11 → numberFieldRingHomDef_8 → AuxNs3287 aux_sym_207 → numberFieldFinrankLogDef_25 := by
  rintro o ⟨cm, pm, hm⟩ ir ⟨E, pE, ch, aux_sym_4184, hh⟩ ⟨aux_sym_3044, pb, hb⟩ ⟨r1, ce, aux_sym_9551, r2⟩ aux_sym_6762
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((o.fld_1204 _ _).2 a b).1
  obtain ⟨cf, pf, hf⟩ := aux_sym_6762 (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  obtain ⟨g, aux_sym_6909, aux_sym_9945, aux_sym_6360⟩ := o.fld_1437 (fun u => (2 * u) ^ ch u)
    ((o.fld_1204 _ _).2 ((o.fld_1204 _ _).2 (Computable.const 2) Computable.id).2.1 aux_sym_4184).2.2.1
  obtain ⟨e₀, p0, e0⟩ : ∃ e₀ : ℕ → ℕ, Computable e₀ ∧ ∀ σ, e₀ σ = ce (σ + σ + 1) :=
    ⟨_, aux_sym_9551.comp (ad (ad .id .id) (.const 1)), fun _ => rfl⟩
  obtain ⟨s₁, p1, e1⟩ : ∃ s₁ : ℕ → ℕ, Computable s₁ ∧ ∀ σ, s₁ σ = σ + σ + cm σ + e₀ σ + e₀ σ :=
    ⟨_, ad (ad (ad (ad .id .id) pm) p0) p0, fun _ => rfl⟩
  obtain ⟨s₂, p2, e2⟩ : ∃ s₂ : ℕ → ℕ, Computable s₂ ∧ ∀ σ, s₂ σ = s₁ σ + cf (s₁ σ) + cf (s₁ σ) :=
    ⟨_, ad (ad p1 (pf.comp p1)) (pf.comp p1), fun _ => rfl⟩
  refine ⟨fun σ => aux_sym_3044 (s₂ σ) * (g (s₂ σ) + 1), ((o.fld_1204 _ _).2 (pb.comp p2) (ad (aux_sym_6909.comp p2) (.const 1))).2.1, ?_⟩
  intro σ N n d s M K _ _ G hσ M0 aux_sym_1403 gt go
  have nN := ((o.aux_sym_8186 N n K _).2 ((o.aux_sym_8186 N n K _).1 d 0 0 aux_sym_1403).1).2.2 inferInstance
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨e, le, y, rc, aux_sym_10865⟩ := r2 (σ + σ + 1) N _ d (s + 1) M K G (by omega) M0 gt.1.1 go
  have aux_sym_8938 := (r1 N _ e K ℂ _ φ G).1 _ rc
  rw [aux_sym_6188, Set.image_insert_eq, map_zero, ← Set.range_comp] at aux_sym_8938
  have fa := ((o.gen N K _ G).2.2.2 ℂ φ).2.2.2 n d 0 0 gt.1
  have aux_sym_6072 := ((o.sat N K _).2.2.2.2.2.2 ℂ φ).2.2.2.2 n d 0 0 aux_sym_1403
  rw [AuxNs138.eq_of_ring_hom_lem_332 o] at aux_sym_6072
  have pr : (aux_decl_279 (gen (aux_sym_10091 φ G))).IsPrime := by
    obtain ⟨P, a, b, -⟩ := aux_sym_1403.integral ℂ φ
    rwa [← AuxNs138.eq_of_ring_hom_lem_332 o, ← show P = aux_decl_279 _ from Ideal.ext b]
  have ga : mvpolyEvalSumDef n d (cm σ) e (aux_sym_10091 φ G) := by
    obtain ⟨aux_sym_1305, R, _, _, x, g1, g2, aux_sym_8244, aux_sym_10718⟩ := gt
    obtain ⟨⟨R', _, _, j, aux_sym_6083⟩, up⟩ := (o.fld_2073 N d K R _ G x aux_sym_1305.1 g1).2.2.2 ℂ φ
    obtain ⟨a, -, b⟩ := up R' j aux_sym_8244 aux_sym_6083
    obtain ⟨z, hz⟩ := AuxNs138.aux_decl_19 (aux_sym_6083.2.2.trans g2)
    have := charZero_of_injective_algebraMap (algebraMap ℂ R').injective
    obtain ⟨D, hD⟩ := (o.aux_sym_7306 ℂ R').2.1 n z hz.1
    refine (hm σ).2 N n d ℂ R' _ _ _ z D fa a ⟨(o.fld_2073 N d ℂ R' _ _ _ fa.1 a).2.1, hz, hD⟩ (by omega) aux_sym_6072 (b.2 aux_sym_10718) e fun l => ?_
    obtain ⟨q, -, u⟩ := aux_sym_8938.2 l
    exact Ideal.mem_span_range_iff_exists_fun.2 ⟨q, u.symm⟩
  have a0 := e0 σ
  have a1 := e1 σ
  have a2 := e2 σ
  obtain ⟨k, aux_sym_3262, h⟩ := hf (s₁ σ) ⟨s, N, n, d, cm σ, 0, e, ce (σ + σ + 1), aux_sym_10091 φ G, φ ∘ y, 1⟩ ⟨show s + N + n + d + cm σ + 0 + e + ce (σ + σ + 1) ≤ s₁ σ by omega,
    fun j => (fa.1 j).totalDegree_le.trans (show d ≤ s₁ σ by omega)⟩
  obtain ⟨p, lp, τ, c1, c2⟩ := h ⟨(hm σ).1, nN⟩ fa.1 (fun e _ => (o.aux_sym_710 N d ℂ _ _ fa.1 _).1 fa.2.1 e)
    ((ir N d ℂ _ _ fa.1 _ fa.2.1).1 pr k) ga aux_sym_8938
  obtain ⟨τ, rfl, aux_sym_10146⟩ := ((o.transfer _ K ℂ φ _ k p y).2 τ).1 c1
  have l1 : (1 : ℝ) ≤ 1 + Real.log M + Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    linarith [Real.log_natCast_nonneg M, Real.log_intCast_nonneg (discr K)]
  have hτ := fun a => (hh (s₁ σ + k + k) k p M _ K y τ (by omega) lp M0 aux_sym_10146 aux_sym_10865 a).trans (mul_le_mul_of_nonneg_right
    (show ((2 * Module.finrank ℚ K : ℝ)) ^ ch (s₁ σ + k + k) ≤ ((2 * (s₁ σ + k + k)) ^ ch (s₁ σ + k + k) : ℕ) by
      exact_mod_cast Nat.pow_le_pow_left (by omega) _) (zero_le_one.trans l1))
  beta_reduce
  generalize 1 + Real.log M + Real.log |(discr K : ℝ)| = B at l1 hτ ⊢
  refine AuxNs138.up (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (le_of_eq (by rw [Nat.cast_mul, mul_assoc]))
    (hb (s₂ σ) N n d k _ p K _ φ G y τ ((g (s₂ σ) + 1 : ℕ) * B) (by omega)
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.succ_pos _)) l1) gt c2 fun a => (hτ a).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((aux_sym_6360 (s₁ σ + k + k)).trans (aux_sym_9945 (show s₁ σ + k + k ≤ s₂ σ by omega))).trans (Nat.le_succ _))) (zero_le_one.trans l1)))


section
open aux_sym_4970 aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_4033.aux_sym_7037.aux_sym_10384
attribute [local irreducible] evalProdDef_2 mvpolyEvalDef_6 mvpolyEvalSumDef optionDef_24 optionEvalDef_3 auxDef_76 AuxStruct101 aux_sym_10420 aux_sym_6188 aux_sym_3715 aux_sym_4970.AuxStruct245.aux_sym_2464 aux_sym_4950 AuxStruct54 aux_sym_6522 aux_sym_328

theorem aux_sym_6762 : AuxStruct91 → auxDef_13483 → complexDef_353 → auxDef_1988 aux_sym_207 := by
  intro o gt bi Γ D k hs hN hn hd ha hb he hT hk hG hy hg E hE
  have K : AuxStruct41 := o.toLogStruct8.toAuxStruct41
  have y := aux_sym_7006 K hN
  have s1 : aux_sym_4937 Γ fun z => (D z).s + 1 := aux_lem_11114 K hs (aux_sym_2745 1)
  have n1 : aux_sym_4937 Γ fun z => (D z).n + 1 := aux_lem_11114 K hn (aux_sym_2745 1)
  have hc : aux_sym_4937 Γ fun z => (D z).N - ((D z).n + 1) := aux_lem_20048 K hN n1
  have aux_sym_8307 := aux_sym_7006 K s1
  have aux_sym_6521 := aux_sym_7006 K hT
  have a1 := aux_sym_5420 K (aux_sym_10707 K (aux_sym_2745 1) ha) (aux_sym_10707 K n1 hN)
  have sz := (o.fld_889.1 Γ _ aux_sym_6521).1 (fun z => (D z).y) hy
  have m := aux_lem_409 K Γ fun z => Fin ((D z).s + 1)
  have q := fun Z b aux_sym_5944 hb => (o.fld_889.1 (Γ.aux_sym_9982 fun z => Fin ((D z).s + 1)) _ (aux_sym_9633 K m y)).2 Z (fun z => (D z.1).G z.2) b aux_sym_5944 hG hb
  have a2 := aux_lem_13111 K aux_sym_8307 (q (fun _ => Set.univ) (fun z => (D z.1).d) (aux_sym_3149.complex_mem_lem_81 K _) (aux_sym_4826 K m hd :)).2.2.1
  have a3 := aux_sym_6763.aux_le_lem_7224 K hk (Φ := fun z e => evalProdDef_2 ((D z).N - ((D z).n + 1)) (D z).d e (D z).G) fun Δ σ c e aux_sym_7719 =>
    (o.fld_716 Δ _ (aux_sym_9633 K c aux_sym_8307) (fun b => (D (σ b)).N) (fun b => (D (σ b)).G) (aux_sym_4826 K c hN :) (aux_sym_3149.aux_sym_1208 K c (G := fun z => (D z).G) hG :)
      (fun b => (D (σ b)).N - ((D (σ b)).n + 1)) (fun b => (D (σ b)).d) e (aux_sym_4826 K c hc :) (aux_sym_4826 K c hd :) aux_sym_7719).1
  have g := gt Γ _ aux_sym_8307 (fun z => (D z).N) (fun z => (D z).G) hN hG (fun z => (D z).n) (fun z => (D z).d) fun z => (D z).a
  have aux_sym_6438 := (g k hn hd ha hk).1
  have aux_sym_6135 := (g (fun z => (D z).e) hn hd ha he).2
  have aux_sym_1912 := aux_lem_13111 K aux_sym_8307 (q (fun z => aux_sym_6188 (D z.1).y) (fun z => (D z.1).e)
    (pS K m (S := fun z => {u : Unit → ℂ | u () ∈ aux_sym_6188 (D z).y}) sz :) (aux_sym_4826 K m he :)).2.1
  have sg := (o.fld_251.2 Γ _ aux_sym_8307 (fun z => (D z).N) (fun z => (D z).G) hN hG).2 _ hc
  have aux_sym_569 := aux_sym_6838 K aux_sym_8307 (aux_sym_10172 K (aux_sym_4196 K aux_sym_8307 hc) (aux_sym_4196 K y hc))
  have a7 := aux_sym_5436 K y (Φ := fun z l => auxDef_76 (aux_sym_6188 (D z).y) (D z).e (aux_sym_10420 ((D z).N - ((D z).n + 1)) (D z).G) (X l ^ (D z).e)) fun Δ σ c l hl => by
    have p := o.fld_251.1 Δ _ (aux_sym_9633 K c y)
    have x := p.1 l hl
    exact o.fld_889.2.1 Δ _ (aux_sym_9633 K c aux_sym_569) (fun b => (D (σ b)).N) (fun b => aux_sym_10420 ((D (σ b)).N - ((D (σ b)).n + 1)) (D (σ b)).G) (aux_sym_4826 K c hN :)
      (aux_sym_3149.aux_sym_1208 K c (G := fun z => aux_sym_10420 ((D z).N - ((D z).n + 1)) (D z).G) sg :) (fun b => aux_sym_6188 (D (σ b)).y) (fun b => (D (σ b)).e)
      (fun b => X (l b) ^ (D (σ b)).e) (pS K c (S := fun z => {u : Unit → ℂ | u () ∈ aux_sym_6188 (D z).y}) sz :) (aux_sym_4826 K c he :)
      ((p.2.2.1 _ _ x x).2.2.2.1 (fun b => (D (σ b)).e) (aux_sym_4826 K c he :))
  have aux_sym_10581 := aux_sym_1504 K hk (Φ := fun z p => ∃ τ : Fin p → ℂ, optionDef_24 (E z) (k z) (D z).y τ ∧ optionEvalDef_3 (D z).n (k z) (D z).G (D z).y τ)
    fun Δ σ c p hp => aux_sym_1878 K (aux_sym_7006 K hp) (Φ := fun b τ => optionDef_24 (E (σ b)) (k (σ b)) (D (σ b)).y τ ∧
      optionEvalDef_3 (D (σ b)).n (k (σ b)) (D (σ b)).G (D (σ b)).y τ) fun Θ ρ c' τ hτ => by
      have u := aux_decl_406 K c c'
      have v := aux_sym_1632 K u (x := fun z => (D z).y) hy
      have p' := aux_sym_4826 K c' hp
      exact aux_sym_5420 K (o.fld_1838 Θ _ (aux_sym_9633 K u aux_sym_6521) (fun b => E (σ (ρ b))) (fun b => k (σ (ρ b))) (fun b => p (ρ b)) (fun b => (D (σ (ρ b))).y) τ (aux_sym_4826 K u hE :)
        (aux_sym_4826 K u hk :) p' v hτ) (bi Θ (fun b => D (σ (ρ b))) (fun b => k (σ (ρ b))) (aux_sym_4826 K u hs :) (aux_sym_4826 K u hN :) (aux_sym_4826 K u hn :) (aux_sym_4826 K u hd :)
        (aux_sym_4826 K u ha :) (aux_sym_4826 K u hb :) (aux_sym_4826 K u he :) (aux_sym_4826 K u hT :) (aux_sym_4826 K u hk :) (aux_sym_3149.aux_sym_1208 K u (G := fun z => (D z).G) hG :) v
        (aux_sym_1632 K u (x := fun z (w : Fin (D z).N × Fin (D z).N) => (D z).g w.1 w.2) hg :) (fun b => p (ρ b)) τ p' hτ)
  exact aux_decl_314 (aux_decl_375 K a1 (aux_decl_375 K a2 (aux_decl_375 K a3 (aux_decl_375 K aux_sym_6438 (aux_decl_375 K aux_sym_6135 (aux_decl_375 K (aux_sym_5420 K aux_sym_1912 a7) aux_sym_10581)))))) fun _ => Iff.rfl

end

theorem aux_lem_19710 (o : AuxStruct259) (f : AuxStruct91) (q : AuxStruct295) (aux_sym_3644 : E.AuxNs255) (fb : ringHomAlgHomDef_46) (aux_sym_6746 : auxDef_6560) (aux_sym_3081 : intermediateFieldEventuallyFilterDef)
    (ch : numberFieldFinrankLogDef_19) : AuxNs6685.AuxNs2938 :=
  have ga := q.gauge o
  have sz := q.fld_669 o (aux_sym_3431 o (q.fld_8 o ga (q.aux_sym_7512 o)) (q.fld_2531 o) ch (q.fld_1766 o) (q.fld_846 o)
    (aux_sym_3644 _ (aux_sym_6762 f (q.fld_1542 f) (q.fld_513 f)) (all o fb (q.fld_1156 o ga) (q.fld_2531 o) aux_sym_6746 aux_sym_3081 (q.fld_2893 o) (q.fld_846 o))))
    (q.fld_2740 o)
  q.effective o sz (q.fld_1034 o sz) (q.fld_184 o) (q.fld_1951 o) (q.fld_1535 o)

end aux_sym_7646.K.AuxStruct27
