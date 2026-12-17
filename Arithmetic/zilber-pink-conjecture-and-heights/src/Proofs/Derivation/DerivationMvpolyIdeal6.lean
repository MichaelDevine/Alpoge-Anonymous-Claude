import Proofs.MvPolynomial.MvpolySubmoduleLocalizationMem
import Proofs.Derivation.DerivationMatrixDet49

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.AuxNs64.P
open MvPowerSeries aux_sym_6671.aux_sym_4702 IsLocalRing
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext

section
variable {σ : Type} (V : ValuationSubring ℂ) {F G : MvPowerSeries σ ℂ}
def aux_sym_10610 (σ : Type) : Subring (MvPowerSeries σ ℂ) := (map V.subtype).range
def ringHomCoeffDef : aux_sym_10610 V σ →+* MvPowerSeries σ (ResidueField V) := (map (residue V)).comp (RingEquiv.ofBijective (map V.subtype).rangeRestrict
  ⟨fun _ _ e => ext fun a => Subtype.ext (congrArg (coeff a) (congrArg Subtype.val e)), RingHom.rangeRestrict_surjective _⟩).symm.toRingHom
variable {V}
theorem aux_iff_lem_1414 : aux_sym_4592 V F ↔ F ∈ aux_sym_10610 V σ := ⟨fun h => ⟨fun a => ⟨_, h a⟩, rfl⟩, fun ⟨G, e⟩ a => e ▸ (coeff a G).2⟩
theorem aux_eq_lem_11308 (F : MvPowerSeries σ V) : ringHomCoeffDef V ⟨map V.subtype F, F, rfl⟩ = map (residue V) F :=
  congrArg (map (residue V)) (RingEquiv.symm_apply_apply _ F)
theorem aux_sym_8780 (F : aux_sym_10610 V σ) : aux_sym_10453 V F.1 ↔ ringHomCoeffDef V F = 0 := by
  obtain ⟨_, F, rfl⟩ := F
  rw [aux_eq_lem_11308, MvPowerSeries.ext_iff]
  exact forall_congr' fun a => (aux_iff_lem_1633 (coeff a F)).symm
theorem aux_lem_2365 (h : aux_sym_4592 V F) (h' : aux_sym_4592 V G) : aux_sym_4592 V (F * G) := aux_iff_lem_1414.2 (mul_mem (aux_iff_lem_1414.1 h) (aux_iff_lem_1414.1 h'))
theorem aux_lem_3276 (h : aux_sym_4592 V F) (h' : aux_sym_4592 V G) : aux_sym_4592 V (F - G) := fun a => sub_mem (h a) (h' a)
theorem complex_lem_29 {c : ℂ} (h : c ∈ V) : aux_sym_4592 V (C c : MvPowerSeries σ ℂ) := aux_iff_lem_1414.2 ⟨C ⟨c, h⟩, map_C _ _⟩
theorem aux_lem_32659 (h : aux_sym_10453 V F) : aux_sym_4592 V F := fun a => aux_sym_5023 (h a)
theorem aux_lem_6893 (h : aux_sym_10453 V F) (h' : aux_sym_10453 V G) : aux_sym_10453 V (F + G) := fun a => V.valuation.map_add_lt (h a) (h' a)
theorem aux_lem_27073 (h : aux_sym_10453 V F) (h' : aux_sym_10453 V G) : aux_sym_10453 V (F - G) := fun a => V.valuation.map_sub_lt (h a) (h' a)
theorem aux_iff_lem_573 (h : aux_sym_4592 V F) (h' : aux_sym_4592 V G) : aux_sym_10453 V (F * G) ↔ aux_sym_10453 V F ∨ aux_sym_10453 V G := by
  have := aux_sym_8780 ((⟨F, aux_iff_lem_1414.1 h⟩ : aux_sym_10610 V σ) * ⟨G, aux_iff_lem_1414.1 h'⟩)
  rwa [map_mul, mul_eq_zero, ← aux_sym_8780, ← aux_sym_8780] at this
theorem aux_lem_2140 (h : aux_sym_10453 V F) (h' : aux_sym_4592 V G) : aux_sym_10453 V (F * G) := (aux_iff_lem_573 (aux_lem_32659 h) h').2 (.inl h)
theorem of_complex_lem_908 {σ' : Type} {a : σ → MvPowerSeries σ' ℂ} (s : HasSubst a) (h : ∀ i, aux_sym_4592 V (a i)) :
    (aux_sym_4592 V F → aux_sym_4592 V (subst a F)) ∧ (aux_sym_10453 V F → aux_sym_10453 V (subst a F)) := by
  have k : ∀ d : σ →₀ ℕ, aux_sym_4592 V (d.prod fun s e => a s ^ e) := fun d => aux_iff_lem_1414.2 (prod_mem fun i _ => pow_mem (aux_iff_lem_1414.1 (h i)) _)
  refine ⟨fun f μ => ?_, fun f μ => ?_⟩ <;> rw [coeff_subst s]
  · exact finsum_induction (· ∈ V) (zero_mem _) (fun _ _ => add_mem) fun d => mul_mem (f d) (k d μ)
  · exact finsum_induction (V.valuation · < 1) (by simp) (fun _ _ => V.valuation.map_add_lt) fun d => small (f d) (k d μ)
end

variable {T : aux_sym_6157} {m m' : T.aux_sym_6412} {V : ValuationSubring ℂ} {p : ℕ} {c : m.κ →₀ ℕ} {I : aux_sym_6119 m} {x : T.X}
theorem mvpoly_eq_lem_167 {σ R : Type} [CommRing R] [DecidableEq σ] (i b : σ) (a : R) :
    pderiv i (C a + X b : MvPowerSeries σ R) = if b = i then 1 else 0 := by
  obtain rfl | n := eq_or_ne b i
  · simp
  · first | simp [n, n.symm] | simp [n, pderiv_X_of_ne n] | simp [n, pderiv_X_of_ne n.symm]
theorem aux_lem_6361 {L ι : Type} [Field L] {O : ValuationSubring L} {s : Finset ι} {a b : ι → L} (h : ∀ i, a i ∈ O ∧ b i ∈ O)
    (e : O.valuation (∑ i ∈ s, a i * b i) = 1) : ∃ i ∈ s, O.valuation (b i) = 1 := by_contra fun n =>
  (O.valuation.map_sum_lt one_ne_zero fun i k => mul_comm (b i) _ ▸ small (aux_sym_9905 (h i).2 fun z => n ⟨i, k, z⟩) (h i).1).ne e
theorem aux_sym_7565 (G : AuxStruct77 m V p) {L : Type} [Field L] (ψ : m.A V ⊤ →+* L) {O : ValuationSubring L} (h : ∀ a, ψ a ∈ O) :
    (∀ c ∈ m.χ, O.valuation (ψ ⟨_, m.aux_mem_lem_1651 V c⟩) = 1 → ∃ I, O.valuation (ψ ⟨_, aux_mem_lem_1971 G c I⟩) = 1) ∧
    ∀ i, m.auxDef_5809 V → O.valuation (ψ (aux_sym_5491 m V i)) = 1 → ∃ c ∈ m.χ, O.valuation (ψ ⟨_, m.aux_mem_lem_1651 V c⟩) = 1 := by
  refine ⟨fun c hc e => ?_, fun i k e => ?_⟩
  · obtain ⟨K, π, s, -, g⟩ := G.2
    obtain ⟨N, a, q⟩ := g.gen.2 c hc
    obtain ⟨I, -, u⟩ := aux_lem_6361 (s := .univ) (a := fun I => ψ ⟨_, m.aux_le_lem_2611 (a I).2⟩)
      (b := fun I => ψ ⟨_, mul_mem (m.aux_mem_lem_1810 V (I 0)) (aux_mem_lem_31 G I)⟩) (fun _ => ⟨h _, h _⟩) (by
        simp only [← map_mul, ← map_sum]
        exact (congrArg _ (congrArg ψ (Subtype.ext (by simpa using q.symm)))).trans
          (show O.valuation (ψ (⟨_, m.aux_mem_lem_1651 V c⟩ ^ N)) = 1 by rw [map_pow, map_pow, e, one_pow]))
    exact ⟨I, (congrArg O.valuation (map_mul ψ ⟨_, m.aux_mem_lem_1651 V c⟩ ⟨_, mul_mem (m.aux_mem_lem_1810 V (I 0)) (aux_mem_lem_31 G I)⟩)).trans (by
      rw [map_mul, e, u, mul_one])⟩
  · obtain ⟨N, a, q⟩ := k i
    exact aux_lem_6361 (a := fun c => ψ (a c)) (fun _ => ⟨h _, h _⟩) (by
      simp only [← map_mul, ← map_sum]
      exact (congrArg _ (congrArg ψ (Subtype.ext (by simpa [aux_sym_5491] using q.symm)))).trans
        (show O.valuation (ψ (aux_sym_5491 m V i ^ N)) = 1 by rw [map_pow, map_pow, e, one_pow]))

theorem aux_sym_8036 (h : V.valuation (T.ev x (aux_sym_260 m c I)) = 1) : T.ev x (aux_sym_260 m c I) ≠ 0 ∧ aux_sym_260 m c I ≠ 0 :=
  ⟨(aux_iff_lem_1376.1 h).1, fun e => (aux_iff_lem_1376.1 h).1 (by rw [e, map_zero])⟩

theorem coeff_eq_lem_50 (G : AuxStruct77 m V p) (hc : c ∈ m.χ) (h : T.ev x (aux_sym_260 m c I) ≠ 0) {Θ τ} (t : aux_sym_4578 m V c I Θ) (k : aux_sym_3296 m x I τ) (f : T.R) (a) (h' g : T.R)
    (e : T.ι h' * coeff a (Θ (T.ι f)) = T.ι g) : T.ev x h' * coeff a (τ f) = T.ev x g := by
  obtain ⟨τ', k', q⟩ := t.ev x h
  rw [aux_sym_6015 G hc h τ τ' k.1 k'.1 fun b => (k.2 b).trans (k'.2 b).symm]
  exact q f a h' g e

theorem inj (ge : aux_sym_8992) : auxDef_3965 := by
  intro T m V p G x
  refine ⟨fun h => ?_, fun I τ ⟨h, ⟨c, hc, u⟩, t⟩ => ?_⟩
  · obtain ⟨c, hc, u⟩ := h.2
    obtain ⟨I, u⟩ := (aux_sym_7565 G ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) fun a => m.aux_mem_lem_930 h.1 a a.2).1 c hc u
    obtain ⟨Θ, t⟩ := aux_sym_5344 T m V p G c hc I (aux_sym_8036 u).2
    exact ⟨I, (t.ev x (aux_sym_8036 u).1).imp fun τ a => ⟨h, ⟨c, hc, u⟩, a.1⟩⟩
  obtain ⟨Θ, θ⟩ := aux_sym_5344 T m V p G c hc I (aux_sym_8036 u).2
  have aux_sym_6690 : ∀ a : m.A V ⊤, aux_sym_4592 V (τ a.1) := fun a μ => by
    obtain ⟨N, g, e, b⟩ := θ.reg a μ
    have := congrArg V.valuation (coeff_eq_lem_50 G hc (aux_sym_8036 u).1 θ t _ _ _ _ e)
    rw [map_mul, map_pow, map_pow, u, one_pow, one_mul] at this
    exact (V.valuation_le_one_iff _).1 (this ▸ aux_sym_4613 (m.aux_mem_lem_930 h.1 g (b a.2)))
  let ρ := (ringHomCoeffDef V).comp (((τ : T.R →+* AuxNs30 T ℂ).comp (m.A V ⊤).subtype).codRestrict _ fun a => aux_iff_lem_1414.1 (aux_sym_6690 a))
  have e : ∀ a, aux_sym_10453 V (τ a.1) ↔ ρ a = 0 := fun a => aux_sym_8780 ⟨_, aux_iff_lem_1414.1 (aux_sym_6690 a)⟩
  have sp : m.aux_sym_251 V ⊤ ≤ RingHom.ker ρ := Ideal.span_le.2 fun a ⟨b, l, q⟩ => (e a).1 fun μ => by
    classical
    rw [q, AlgHom.commutes, alg_hom_complex_eq_lem, coeff_C]
    split_ifs
    exacts [l, by simp]
  have i := IsFractionRing.injective (AuxNs30 T (ResidueField V)) (FractionRing (AuxNs30 T (ResidueField V)))
  refine fun a => ⟨aux_sym_6690 a, (e a).trans ⟨fun z => ge T m V p G _ ((algebraMap _ (FractionRing (AuxNs30 T (ResidueField V)))).comp ρ)
    (aux_sym_5491 m V ∘ I) I (fun _ => rfl)
    (fun a b => (congrArg _ (sp b)).trans (map_zero _)) (fun P q μ => ?_) a ((congrArg _ z).trans (map_zero _)), fun b => sp b⟩⟩
  obtain ⟨hp, K, π, s, -, g⟩ := G
  have := Fact.mk hp
  have := aux_lem_21176 hp g.aux_sym_4978.1
  let χ := MvPolynomial.eval₂Hom ((C (σ := Fin (T.n + 1))).comp (ZMod.castHom dvd_rfl (ResidueField V))) fun b => ρ (aux_sym_5491 m V (I b))
  have y : ∀ b, ρ (aux_sym_5491 m V (I b)) = C (residue V ⟨_, h.1 (I b)⟩) + X b := fun b =>
    (congrArg (ringHomCoeffDef V) (Subtype.ext ((t.2 b).trans (by simp)))).trans ((aux_eq_lem_11308 (C ⟨_, h.1 (I b)⟩ + X b)).trans (by simp))
  have d : ∀ j Q, χ (MvPolynomial.pderiv j Q) = pderiv j (χ Q) := fun j Q => by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [χ]
    | add P Q a b => simp only [map_add, a, b]
    | mul_X P l a =>
      have : χ (MvPolynomial.pderiv j (.X l)) = pderiv j (χ (.X l)) := by
        rw [MvPolynomial.pderiv_X, Pi.single_apply, apply_ite χ, map_one, map_zero, MvPolynomial.eval₂Hom_X', y, mvpoly_eq_lem_167]
      simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, a, this]
  have := MvPolynomial.ext_iff.1 (eq_zero_of_mvpoly_ideal_lem_2 (RingHom.ker χ) ⟨RingHom.ker_ne_top χ, fun h => mul_eq_zero.1
    ((map_mul χ _ _).symm.trans h)⟩ (fun j Q b => by
    rw [RingHom.mem_ker, d, b, map_zero]) (P.map (Int.castRingHom _)) (.trans (RingHom.congr_fun
      (f := χ.comp (MvPolynomial.map _)) (g := ρ.comp (MvPolynomial.aeval (aux_sym_5491 m V ∘ I)).toRingHom)
        (MvPolynomial.ringHom_ext (by simp) (by simp [χ])) P) (i (q.trans (map_zero _).symm)))) μ
  replace this := this.trans (show _ = 0 by simp)
  rwa [MvPolynomial.coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at this

theorem aux_sym_4111 {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} (h : aux_sym_6687 r) (b : κ) : ∃ a a', r a' ≠ 0 ∧ b * r a' = r a := by
  obtain ⟨a, a', rfl⟩ := h.2 b
  by_cases z : r a' = 0
  · exact ⟨0, 1, by simp, by simp [z]⟩
  · exact ⟨a, a', z, div_mul_cancel₀ _ z⟩

theorem aux_decl_49 (G : AuxStruct77 m' V p) {s g Φ I' τ'} {τ : T.R →ₐ[aux_sym_4014] AuxNs30 T ℂ} (b : aux_sym_5800 s g Φ) (t : ∀ f, constantCoeff (τ f) = T.ev x f)
    (k : auxDef_1495 m' V (s • g • x) I' τ') (h : ∀ j, aux_sym_4592 V (τ (Φ (m'.z j)))) (f : T.R) :
    (aux_sym_4592 V (τ' f) → aux_sym_4592 V (τ (Φ f))) ∧ (aux_sym_10453 V (τ' f) → aux_sym_10453 V (τ (Φ f))) := by
  obtain ⟨k, ⟨c, hc, u⟩, t'⟩ := k
  have e : ∀ f, constantCoeff (τ (Φ f)) = T.ev (s • g • x) f := fun f => (t _).trans (b x f)
  rw [show τ (Φ f) = _ from aux_sym_60 T m' V p G c hc _ I' τ' (aux_sym_8036 u).1 t' _ (τ.comp Φ) e f]
  exact of_complex_lem_908 (hasSubst_of_constantCoeff_zero fun j => by simp [e]) fun j => aux_lem_3276 (h _) (complex_lem_29 (k.1 _))

theorem aux_sym_158 (aux_sym_9412 : auxDef_3965) : auxDef_10406 := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' m'' h_step_54886 _ r'' s g Φ φ x I τ Φ' φ' I' τ' b k c k' c' a''
  have ch := aux_decl_49 G' b k.2.2.1 k' fun j => (c (aux_sym_5491 m' V j)).1
  have i := (aux_sym_9412 T m V p G x).2 I τ k
  have u := (ch _).1 (c' a'').1
  refine ⟨u, fun a b e => ?_⟩
  obtain ⟨a₁, b₁, z₁, e₁⟩ := aux_sym_4111 R' (φ' (r'' a''))
  obtain ⟨a₂, d, z₂, e₂⟩ := aux_sym_4111 R (φ (r' a₁))
  obtain ⟨b₂, d', z₃, e₃⟩ := aux_sym_4111 R (φ (r' b₁))
  have s0 := (i (a₂ * b * d' - a * b₂ * d)).2.2 ((R.1 _).1 (by
    simp only [map_sub, map_mul, ← e₂, ← e₃, ← e₁, ← e, RingHom.comp_apply]; ring))
  refine ((aux_iff_lem_573 (i (b₂ * d)).1 (by rw [map_sub, map_mul]; exact aux_lem_3276 (aux_lem_2365 u (i b).1) (i a).1)).1 ?_).resolve_left
    fun z => mul_ne_zero (e₃ ▸ mul_ne_zero ((map_ne_zero φ).2 z₁) z₃) z₂ ((map_mul r _ _).symm.trans ((R.1 _).2 ((i _).2.1 z)))
  convert aux_lem_6893 (aux_lem_27073 (aux_lem_6893 (aux_lem_2140 ((ch _).2 ((c' a'').2 _ _ e₁)) (i (d * d' * b)).1) (aux_lem_2140 ((c a₁).2 _ _ e₂) (i (d' * b)).1))
    (aux_lem_2140 ((c b₁).2 _ _ e₃) (aux_lem_2365 u (i (d * b)).1))) s0 using 1
  simp only [map_sub, map_mul, Subring.coe_mul, AddSubgroupClass.coe_sub, AlgEquiv.trans_apply]
  ring

end aux_sym_6671.AuxNs64.P
