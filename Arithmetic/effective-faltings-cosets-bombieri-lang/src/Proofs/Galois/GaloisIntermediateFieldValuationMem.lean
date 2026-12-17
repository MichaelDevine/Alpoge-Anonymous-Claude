module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Proofs.Galois.GaloisIntermediateFieldNumberField29

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs2317
open MvPolynomial

theorem aux_mem_lem_125 {A : Type} [AddCommGroup A] {H H₀ : AddSubgroup A} (h₀ : H₀ ≤ H)
    (hfi : (H₀.addSubgroupOf H).FiniteIndex) (aux_sym_2075 : AuxNs53 H₀) {N : ℕ} (hN : N ≠ 0)
    (hfin : {x : A | N • x = 0}.Finite) : ∃ U : Set A, U.Finite ∧ ∀ x, N • x ∈ H → ∃ u ∈ U, x - u ∈ H := by
  classical
  haveI : Finite (H ⧸ H₀.addSubgroupOf H) := AddSubgroup.finite_quotient_of_finiteIndex
  refine ⟨⋃ r ∈ Set.range fun q : H ⧸ H₀.addSubgroupOf H => ((q.out : H) : A), {x | N • x = r}, ?_, ?_⟩
  · refine (Set.finite_range _).biUnion fun r _ => ?_
    by_cases hr : ∃ x₀, N • x₀ = r
    · obtain ⟨x₀, rfl⟩ := hr
      refine (hfin.image (x₀ + ·)).subset fun x hx => ⟨x - x₀, ?_, by abel⟩
      simp only [Set.mem_setOf_eq] at hx ⊢
      rw [smul_sub, hx, sub_self]
    · exact Set.finite_empty.subset fun x hx => hr ⟨x, hx⟩
  · intro x hx
    have hq : -((QuotientAddGroup.mk (⟨N • x, hx⟩ : H) : H ⧸ H₀.addSubgroupOf H).out) + ⟨N • x, hx⟩ ∈
        H₀.addSubgroupOf H := (QuotientAddGroup.eq).1 (QuotientAddGroup.out_eq' _)
    rw [AddSubgroup.mem_addSubgroupOf] at hq
    obtain ⟨h', hh', hN'⟩ := aux_sym_2075 N hN _ hq
    refine ⟨x - h', Set.mem_biUnion
      (Set.mem_range_self (QuotientAddGroup.mk (⟨N • x, hx⟩ : H) : H ⧸ H₀.addSubgroupOf H)) ?_, by simpa using h₀ hh'⟩
    simp only [Set.mem_setOf_eq]
    rw [smul_sub, hN']
    push_cast
    abel

theorem aux_eq_lem_9859 {E : Type} [Field E] (O : ValuationSubring E) {p m : ℕ} (hp : p.Prime)
    (h_step_9840 : O.valuation (p : E) < 1) (hm : ¬ p ∣ m) : O.valuation (m : E) = 1 := by
  have hle : ∀ n : ℤ, O.valuation (n : E) ≤ 1 := fun n => (O.valuation_le_one_iff _).2 (intCast_mem O n)
  refine le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O m)) (not_lt.1 fun hlt => ?_)
  have h1 : ((p : ℤ) * Nat.gcdA p m + m * Nat.gcdB p m : ℤ) = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, (hp.coprime_iff_not_dvd.2 hm).gcd_eq_one, Nat.cast_one]
  have h2 : ((p : E) * (Nat.gcdA p m : E) + (m : E) * (Nat.gcdB p m : E)) = 1 := by
    have := congrArg (Int.cast : ℤ → E) h1
    push_cast at this
    exact this
  have : O.valuation (1 : E) < 1 := by
    rw [← h2]
    apply Valuation.map_add_lt
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) h_step_9840
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hlt
  simp at this

theorem mem_of_prime_lem_86 {A : Type} [AddCommGroup A] (hB : AuxNs2249) (H : AddSubgroup A)
    (τ : Module.End ℤ A) (hτ : ∀ b ∈ H, τ b ∈ H) {p : ℕ} (hp : p.Prime) (h2 : ∀ x, p ^ 2 • x ∈ H → τ x - x ∈ H)
    {t : A} {e : ℕ} (he : p ^ e • (τ t - t) ∈ H) (ht : τ t - t ∉ H) :
    ∃ j : ℕ, (τ ^ j) t - t ∉ H ∧ p • ((τ ^ j) t - t) ∈ H := by
  let τ' : Module.End ℤ (A ⧸ H) := (QuotientAddGroup.map H H τ.toAddMonoidHom fun b hb => hτ b hb).toIntLinearMap
  have aux_sym_1068 : ∀ x, τ' (QuotientAddGroup.mk x) = QuotientAddGroup.mk (τ x) := fun x => rfl
  have aux_sym_5406 : ∀ j x, (τ' ^ j) (QuotientAddGroup.mk x) = QuotientAddGroup.mk ((τ ^ j) x) := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih => intro x; rw [pow_succ, Module.End.mul_apply, aux_sym_1068, ih, pow_succ, Module.End.mul_apply]
  have hmem : ∀ x y : A, (QuotientAddGroup.mk x : A ⧸ H) = QuotientAddGroup.mk y ↔ x - y ∈ H :=
    fun x y => QuotientAddGroup.eq_iff_sub_mem
  have aux_sym_6647 : ∀ (n : ℕ) (x : A), n • ((QuotientAddGroup.mk x : A ⧸ H)) = 0 ↔ n • x ∈ H := fun n x => by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  have hfix : ∀ w : A ⧸ H, p ^ 2 • w = 0 → τ' w = w := by
    intro w hw
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective w
    rw [aux_sym_1068, hmem]
    exact h2 x ((aux_sym_6647 _ x).1 hw)
  have aux_sym_8036 : τ' (QuotientAddGroup.mk t) ≠ QuotientAddGroup.mk t := by
    rw [aux_sym_1068]; exact fun h => ht ((hmem _ _).1 h)
  have h_step_26621 : p ^ e • (τ' (QuotientAddGroup.mk t) - QuotientAddGroup.mk t) = 0 := by
    rw [aux_sym_1068, ← QuotientAddGroup.mk_sub, aux_sym_6647]; exact he
  obtain ⟨j, hj1, hj2⟩ := hB (A ⧸ H) τ' p hp hfix _ e aux_sym_8036 h_step_26621
  rw [aux_sym_5406, ← QuotientAddGroup.mk_sub, aux_sym_6647] at hj2
  exact ⟨j, fun h => hj1 (by rw [aux_sym_5406]; exact (hmem _ _).2 h), hj2⟩

variable (S : AuxNs1802)

theorem aux_iff_lem_613 (O : ValuationSubring S.E) (a : S.G.AuxStruct13 S.E) :
    S.Integral O a ↔ ∃ x, a.AuxNs346 x ∧ ∃ o, S.ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O := by
  constructor
  · rintro ⟨x, hx, h_step_30374, o, ho, aux_sym_6589⟩
    have hxo : x o ≠ 0 := fun h => by simp [h] at aux_sym_6589
    refine ⟨x, hx, o, ho, hxo, fun l => (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_div₀, aux_sym_6589, div_one]
    exact (O.valuation_le_one_iff _).2 (h_step_30374 l)
  · rintro ⟨x, hx, o, ho, hxo, hr⟩
    refine ⟨(x o)⁻¹ • x, hx.smul (inv_ne_zero hxo), fun l => ?_, o, ho, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]; exact hr l
    · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hxo, map_one]

theorem eq_of_alg_hom_lem_141 {O : ValuationSubring S.E} {q : ℕ} {τ : S.E ≃ₐ[S.k] S.E} (hτ : auxDef_824 O q τ)
    {a : S.E} (ha : a ∈ O) (aux_sym_6589 : O.valuation a = 1) : O.valuation (τ a) = 1 := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at aux_sym_6589
  have hinv : a⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, aux_sym_6589, inv_one])
  have h1 : τ a ∈ O := (hτ.1 a).1 ha
  have h2 : (τ a)⁻¹ ∈ O := by rw [← map_inv₀]; exact (hτ.1 _).1 hinv
  have aux_sym_8036 : τ a ≠ 0 := (map_ne_zero τ).2 ha0
  exact (O.valuation_eq_one_iff ⟨τ a, h1⟩).1
    (isUnit_iff_exists_inv.2 ⟨⟨(τ a)⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ aux_sym_8036)⟩)

theorem of_alg_hom_lem_63 {O : ValuationSubring S.E} {q : ℕ} {τ : S.E ≃ₐ[S.k] S.E} (hτ : auxDef_824 O q τ)
    {a : S.G.AuxStruct13 S.E} (h : S.Integral O a) : S.Integral O (S.aux_sym_47 τ a) := by
  obtain ⟨x, hx, h_step_30374, o, ho, aux_sym_6589⟩ := h
  exact ⟨fun l => τ (x l), S.G.aux_lem_17408 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx, fun l => (hτ.1 _).1 (h_step_30374 l), o, ho,
    eq_of_alg_hom_lem_141 S hτ (h_step_30374 o) aux_sym_6589⟩

theorem of_alg_hom_lem_161 {O : ValuationSubring S.E} {τ : S.E ≃ₐ[S.k] S.E} (hτ : auxDef_824 O 1 τ)
    {a : S.G.AuxStruct13 S.E} (h : S.Integral O a) : S.AuxNs56 O (S.aux_sym_47 τ a) a := by
  obtain ⟨x, hx, h_step_30374, o, ho, aux_sym_6589⟩ := h
  exact ⟨fun l => τ (x l), x, S.G.aux_lem_17408 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx, hx,
    ⟨fun l => (hτ.1 _).1 (h_step_30374 l), o, ho, eq_of_alg_hom_lem_141 S hτ (h_step_30374 o) aux_sym_6589⟩,
    fun l => by simpa using hτ.2 _ (h_step_30374 l)⟩

theorem eq_zero_of_prime_lem_16 {O : ValuationSubring S.E} {p : ℕ} (hp : p.Prime) (h_step_9840 : O.valuation (p : S.E) < 1)
    (hL : ∀ (u : S.G.AuxStruct13 S.E) (m : ℕ), S.AuxNs56 O u 0 → O.valuation (m : S.E) = 1 → m • u = 0 → u = 0)
    {H₁ : AddSubgroup (S.G.AuxStruct13 S.E)} (hH₁ : ∀ u, u ∈ H₁ ↔ S.AuxNs56 O u 0) {u : S.G.AuxStruct13 S.E} (hu : u ∈ H₁)
    {n : ℕ} (hn : n ≠ 0) (h_step_13830 : n • u = 0) : ∃ e : ℕ, p ^ e • u = 0 := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  refine ⟨e, hL _ m ((hH₁ _).1 (H₁.nsmul_mem hu _)) (aux_eq_lem_9859 O hp h_step_9840 hm) ?_⟩
  rw [← mul_nsmul', mul_comm m]
  exact h_step_13830

theorem eq_of_galois_intermediate_field_lem (F : IntermediateField S.k S.E) {γ : S.G.AuxStruct13 S.E}
    (hF : ∀ x b, γ.AuxNs346 x → x b = 1 → ∀ l, x l ∈ F) {τ : S.E ≃ₐ[S.k] S.E} (hτ : τ ∈ F.fixingSubgroup) :
    S.aux_sym_47 τ γ = γ := by
  obtain ⟨o, -, ho⟩ := (AuxNs3590.AuxStruct13.aux_lem_21389 γ).aux_lem_175
  have hx := (AuxNs3590.AuxStruct13.aux_lem_21389 γ).smul (inv_ne_zero ho)
  have hxo : ((γ.1.rep o)⁻¹ • γ.1.rep) o = 1 := by
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ ho]
  have h1 := S.G.aux_lem_17408 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx
  have heq : (fun l => (τ : S.E →ₐ[S.k] S.E) (((γ.1.rep o)⁻¹ • γ.1.rep) l)) = (γ.1.rep o)⁻¹ • γ.1.rep := by
    ext l
    have := (mem_fixingSubgroup_iff _).1 hτ _ (hF _ o hx hxo l)
    rw [AlgEquiv.smul_def] at this
    simpa using this
  rw [heq] at h1
  exact AuxNs3590.AuxStruct13.AuxNs346.ext h1 hx

theorem mem_of_alg_hom_subgroup_lem {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (P : S.G.AuxStruct13 K) (Γ : Subgroup (S.E ≃ₐ[S.k] S.E)) (hΓ : ∀ τ ∈ Γ, ∀ p, p ∈ S.aux_sym_2671 P ↔ S.aux_sym_47 τ p ∈ S.aux_sym_2671 P)
    {τ : S.E ≃ₐ[S.k] S.E} (hτ : τ ∈ Γ) {b : S.G.AuxStruct13 S.E} (hb : b ∈ S.aux_sym_9847 P) :
    S.aux_sym_47 τ b ∈ S.aux_sym_9847 P := by
  rw [S.aux_iff_lem_1318] at hb ⊢
  intro p hp
  have h1 : S.aux_sym_47 τ (S.aux_sym_47 τ⁻¹ p) = p := by
    rw [← Module.End.mul_apply, ← S.aux_sym_10662, mul_inv_cancel, S.aux_sym_324, Module.End.one_apply]
  have h2 := hb _ ((hΓ τ⁻¹ (inv_mem hτ) p).1 hp)
  rw [← h1, ← map_add]
  exact (hΓ τ hτ _).1 h2

end AuxNs2317

theorem aux_lem_26427 : AuxNs2317 := by
  intro h_step_41530 hCE hSC aux_sym_9857 hFG hGE h_step_50127 h_step_14446 h_step_36498 h_step_41516 h_step_41356 h_step_25942
  intro S K _ _ _ _ P h_step_30207 hgen Γ₀ h_step_34017 h_step_39047 F₀ hF₀
  classical
  obtain ⟨hclosed, h_step_21822⟩ := hSC S K P hgen
  obtain ⟨S₀, h_step_50518, h_step_43661, h_step_17344, -⟩ := hCE S (S.aux_sym_9847 P) hclosed
  obtain ⟨F₁, hF₁, h_step_54564, -⟩ := aux_sym_9857 S K P
  obtain ⟨F₂, T₂, hF₂, h_step_96⟩ := h_step_41356 S K P hgen
  obtain ⟨T₃, hT₃⟩ := hGE S
  obtain ⟨h_step_29162, h_step_32556⟩ := h_step_30207
  obtain ⟨g, hg⟩ := h_step_34017
  have hex : ∀ γ : S.G.AuxStruct13 S.E, ∃ o, S.ω.Λ o = ∅ ∧ γ.1.rep o ≠ 0 :=
    fun γ => (AuxNs3590.AuxStruct13.aux_lem_21389 γ).aux_lem_175
  choose aux_sym_9350 h_step_41157 using hex
  obtain ⟨p, O, hp, h_step_9840, h_step_21574, h_step_21711⟩ := h_step_36498 S.k S.E (T₂ ∪ T₃ ∪ h_step_29162.image (algebraMap S.k S.E) ∪
    g.biUnion fun γ => Finset.univ.image fun l => γ.1.rep l / γ.1.rep (aux_sym_9350 γ))
  have hT₂ : ∀ t ∈ T₂, t ∈ O := fun t ht =>
    h_step_21574 t (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))
  have h_step_40776 : ∀ t ∈ T₃, t ∈ O := fun t ht =>
    h_step_21574 t (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ht)))
  have hT₄ : ∀ t ∈ h_step_29162, algebraMap S.k S.E t ∈ O := fun t ht =>
    h_step_21574 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)))
  have h_step_6669 : ∀ γ ∈ g, ∀ l, γ.1.rep l / γ.1.rep (aux_sym_9350 γ) ∈ O := fun γ hγ l =>
    h_step_21574 _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨γ, hγ, Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩⟩))
  have h_step_52168 : S.AuxNs6688 O := hT₃ O h_step_40776
  obtain ⟨H, H₁, hH, hH₁, h_step_5198⟩ := h_step_50127 S O h_step_52168
  have h_step_29379 : ∀ a : S.G.AuxStruct13 S.E, (∃ n : ℕ, n ≠ 0 ∧ n • a ∈ Γ₀) → S.Integral O a := by
    have h_step_14267 : ∀ γ ∈ (g : Set (S.G.AuxStruct13 S.E)), γ ∈ H := fun γ hγ =>
      (hH γ).2 ((AuxNs2317.aux_iff_lem_613 S O γ).2
        ⟨_, AuxNs3590.AuxStruct13.aux_lem_21389 γ, aux_sym_9350 γ, (h_step_41157 γ).1, (h_step_41157 γ).2, h_step_6669 γ hγ⟩)
    have h_step_36701 : Γ₀ ≤ H := by rw [← hg]; exact (AddSubgroup.closure_le H).2 h_step_14267
    rintro a ⟨n, hn, hna⟩
    obtain ⟨y, hy, o, ho, hyo, hyr⟩ := (AuxNs2317.aux_iff_lem_613 S O _).1 ((hH _).1 (h_step_36701 hna))
    exact (AuxNs2317.aux_iff_lem_613 S O a).2 ⟨_, AuxNs3590.AuxStruct13.aux_lem_21389 a,
      h_step_32556 S.E O hT₄ n a _ y hn (AuxNs3590.AuxStruct13.aux_lem_21389 a) hy ⟨o, ho, hyo, hyr⟩⟩
  have h_step_30331 : ∀ u : S.G.AuxStruct13 S.E, IsOfFinAddOrder u → S.Integral O u := fun u hu =>
    h_step_29379 u ⟨addOrderOf u, hu.addOrderOf_pos.ne', by rw [addOrderOf_nsmul_eq_zero]; exact Γ₀.zero_mem⟩
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  obtain ⟨U₀, h_step_11924, hU₀⟩ := AuxNs2317.aux_mem_lem_125 h_step_50518 h_step_43661 h_step_17344 hp2 (h_step_41530 S _ hp2)
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  obtain ⟨F₃, h_step_9912, h_step_11679⟩ := hFG S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.E
    (AddSubgroup.closure ((g : Set (S.G.AuxStruct13 S.E)) ∪ U₀))
    ⟨g ∪ h_step_11924.toFinset, by rw [Finset.coe_union, Set.Finite.coe_toFinset]⟩
  haveI := hF₀; haveI := hF₁; haveI := hF₂; haveI := h_step_9912
  let F : IntermediateField S.k S.E := F₀ ⊔ F₁ ⊔ F₂ ⊔ F₃
  have h_step_8992 : FiniteDimensional S.k F := inferInstance
  have h_step_10094 : F₀ ≤ F := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have h_step_46062 : F.fixingSubgroup ≤ F₁.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_right.trans (le_sup_left.trans le_sup_left))
  have h_step_37264 : F.fixingSubgroup ≤ F₂.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_right.trans le_sup_left)
  have h_step_14713 : F.fixingSubgroup ≤ F₃.fixingSubgroup := IntermediateField.fixingSubgroup_le le_sup_right
  have h_step_19350 : ∀ τ ∈ F.fixingSubgroup, ∀ γ ∈ AddSubgroup.closure ((g : Set (S.G.AuxStruct13 S.E)) ∪ U₀),
      S.aux_sym_47 τ γ = γ := fun τ hτ γ hγ => AuxNs2317.eq_of_galois_intermediate_field_lem S F₃ (h_step_11679 γ hγ) (h_step_14713 hτ)
  have h_step_56190 : ∀ τ ∈ F.fixingSubgroup, ∀ γ ∈ Γ₀, S.aux_sym_47 τ γ = γ := fun τ hτ γ hγ =>
    h_step_19350 τ hτ γ (by rw [← hg] at hγ; exact AddSubgroup.closure_mono Set.subset_union_left hγ)
  have h_step_3734 : ∀ τ ∈ F.fixingSubgroup, ∀ u ∈ U₀, S.aux_sym_47 τ u = u := fun τ hτ u hu =>
    h_step_19350 τ hτ u (AddSubgroup.subset_closure (Set.subset_union_right hu))
  have hloc : ∀ τ ∈ F.fixingSubgroup, ∀ q, q ∈ S.aux_sym_2671 P ↔ S.aux_sym_47 τ q ∈ S.aux_sym_2671 P :=
    fun τ hτ => h_step_54564 τ (h_step_46062 hτ)
  have hstab : ∀ τ ∈ F.fixingSubgroup, ∀ b ∈ S.aux_sym_9847 P, S.aux_sym_47 τ b ∈ S.aux_sym_9847 P :=
    fun τ hτ b hb => AuxNs2317.mem_of_alg_hom_subgroup_lem S P F.fixingSubgroup hloc hτ hb
  have h2 : ∀ τ ∈ F.fixingSubgroup, ∀ x, p ^ 2 • x ∈ S.aux_sym_9847 P → S.aux_sym_47 τ x - x ∈ S.aux_sym_9847 P := by
    intro τ hτ x hx
    obtain ⟨u, hu, hxu⟩ := hU₀ x hx
    have e : S.aux_sym_47 τ x - x = S.aux_sym_47 τ (x - u) - (x - u) := by rw [map_sub, h_step_3734 τ hτ u hu]; abel
    rw [e]
    exact sub_mem (hstab τ hτ _ hxu) hxu
  let U : Finset (S.G.AuxStruct13 S.E) := h_step_11924.toFinset.filter (· ∉ S.aux_sym_9847 P)
  let A : Set (S.G.AuxStruct13 S.E) :=
    {t ∈ {q ∈ S.aux_sym_2671 P | ∃ n : ℕ, n ≠ 0 ∧ n • q ∈ Γ₀} | ∀ u ∈ U, t + u ∉ S.aux_sym_2671 P}
  have hA : S.auxDef_7163 P A := h_step_21822 _ U ⟨fun q hq => hq.1, h_step_39047⟩ fun u hu => (Finset.mem_filter.1 hu).2
  have hAst : ∀ τ ∈ F.fixingSubgroup, ∀ t ∈ A, S.aux_sym_47 τ t ∈ A := by
    rintro τ hτ t ⟨⟨aux_sym_3877, n, hn, hnt⟩, htu⟩
    refine ⟨⟨(hloc τ hτ t).1 aux_sym_3877, n, hn, ?_⟩, fun u hu h => htu u hu ?_⟩
    · rw [← map_nsmul, h_step_56190 τ hτ _ hnt]; exact hnt
    · rw [hloc τ hτ, map_add, h_step_3734 τ hτ u (h_step_11924.mem_toFinset.1 (Finset.mem_filter.1 hu).1)]; exact h
  have h_step_47505 : ∀ τ ∈ F.fixingSubgroup, ∀ j : ℕ, ∀ t ∈ A, (S.aux_sym_47 τ ^ j) t ∈ A := by
    intro τ hτ j
    induction j with
    | zero => intro t ht; simpa using ht
    | succ j ih => intro t ht; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hAst τ hτ t ht)
  obtain ⟨-, hL⟩ := h_step_14446 S O h_step_52168
  have aux_sym_7472 : ∀ τ ∈ F.fixingSubgroup, auxDef_824 O 1 τ → ∀ t ∈ A, S.aux_sym_47 τ t - t ∈ S.aux_sym_9847 P := by
    intro τ hτ h_step_55849 t ht
    have hti := h_step_29379 t ht.1.2
    have hd : S.aux_sym_47 τ t - t ∈ H₁ :=
      (h_step_5198 _ ((hH _).2 (AuxNs2317.of_alg_hom_lem_63 S h_step_55849 hti)) t ((hH _).2 hti)).2
        (AuxNs2317.of_alg_hom_lem_161 S h_step_55849 hti)
    obtain ⟨n, hn, hnt⟩ := ht.1.2
    have hnd : n • (S.aux_sym_47 τ t - t) = 0 := by rw [smul_sub, ← map_nsmul, h_step_56190 τ hτ _ hnt, sub_self]
    obtain ⟨e, he⟩ := AuxNs2317.eq_zero_of_prime_lem_16 S hp h_step_9840 hL hH₁ hd hn hnd
    by_contra hns
    obtain ⟨j, hj1, hj2⟩ := AuxNs2317.mem_of_prime_lem_86 h_step_25942 (S.aux_sym_9847 P) (S.aux_sym_47 τ)
      (hstab τ hτ) hp (h2 τ hτ) (by rw [he]; exact zero_mem _) hns
    obtain ⟨u, hu, hdu⟩ := hU₀ _ (by rw [pow_two, mul_nsmul']; exact (S.aux_sym_9847 P).nsmul_mem hj2 p)
    have hus : u ∉ S.aux_sym_9847 P := fun h => hj1 (by simpa using add_mem hdu h)
    have hmem := (S.aux_iff_lem_1318 P _).1 (neg_mem hdu) _ (h_step_47505 τ hτ j t ht).1.1
    apply ht.2 u (Finset.mem_filter.2 ⟨h_step_11924.mem_toFinset.2 hu, hus⟩)
    convert hmem using 1
    abel
  obtain ⟨⟨σ, h_step_119, q, hq, hσ⟩, h_step_44751⟩ := h_step_21711 F h_step_8992
  obtain ⟨Φ₀, h_step_53276, h_step_24817⟩ := h_step_41516 S O h_step_52168 h_step_30331 q σ hq hσ
  obtain ⟨c, hc, hc'⟩ := h_step_96 O h_step_52168 hT₂ p hp h_step_9840 {τ | τ ∈ F.fixingSubgroup ∧ auxDef_824 O 1 τ}
    (fun τ hτ => ⟨h_step_37264 hτ.1, hτ.2⟩) h_step_44751
  refine ⟨F, A, c • Φ₀, h_step_10094, h_step_8992, hA, fun t ht => ht.1.2, ?_, σ, h_step_119, fun τ hτ =>
    ⟨h_step_56190 τ hτ, fun t ht => ⟨hAst τ hτ t ht, ?_⟩⟩⟩
  · intro j hj
    obtain ⟨a, b, R, hR, hab⟩ := h_step_53276 j hj
    refine ⟨a, (c : Polynomial ℤ) * b, c * R, mul_ne_zero (by exact_mod_cast hc) hR, ?_⟩
    rw [nsmul_eq_mul, map_mul, ← hab, map_natCast]
    ring
  · obtain ⟨n, hn, hnt⟩ := ht.1.2
    have hy : n • (S.aux_sym_47 τ t - t) = 0 := by rw [smul_sub, ← map_nsmul, h_step_56190 τ hτ _ hnt, sub_self]
    have aux_sym_5826 : IsOfFinAddOrder (S.aux_sym_47 τ t - t) :=
      isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, hy⟩
    rw [map_nsmul, LinearMap.smul_apply]
    refine hc' _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, by rw [← map_nsmul, hy, map_zero]⟩)
      (h_step_24817 _ aux_sym_5826) ?_
    rintro τ' ⟨h_step_44796, h_step_8786⟩
    let M : AddSubgroup (S.G.AuxStruct13 S.E) :=
      (S.aux_sym_9847 P).comap (S.aux_sym_47 τ' - 1 : Module.End ℤ (S.G.AuxStruct13 S.E)).toAddMonoidHom
    have h_step_14520 : ∀ z, z ∈ M ↔ S.aux_sym_47 τ' z - z ∈ S.aux_sym_9847 P := fun z => Iff.rfl
    have h_step_54427 : ∀ i : ℕ, ((S.aux_sym_47 σ) ^ i) (S.aux_sym_47 τ t - t) ∈ M := by
      intro i
      rw [h_step_14520, map_sub]
      have ha := h_step_47505 σ h_step_119 i _ (hAst τ hτ t ht)
      have hb := h_step_47505 σ h_step_119 i t ht
      rw [map_sub, show ∀ a b : S.G.AuxStruct13 S.E, S.aux_sym_47 τ' a - S.aux_sym_47 τ' b - (a - b) = (S.aux_sym_47 τ' a - a) - (S.aux_sym_47 τ' b - b)
        from fun a b => by abel]
      exact sub_mem (aux_sym_7472 τ' h_step_44796 h_step_8786 _ ha) (aux_sym_7472 τ' h_step_44796 h_step_8786 _ hb)
    have aux_sym_6589 : Polynomial.aeval (S.aux_sym_47 σ) Φ₀ (S.aux_sym_47 τ t - t) ∈ M := by
      rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
      exact M.sum_mem fun i _ => by rw [LinearMap.smul_apply]; exact M.zsmul_mem (h_step_54427 i) _
    exact (h_step_14520 _).1 aux_sym_6589

end AuxNs3019.AuxNs3294
