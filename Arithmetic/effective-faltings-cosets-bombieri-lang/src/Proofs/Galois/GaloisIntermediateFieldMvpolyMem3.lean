module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Proofs.Galois.GaloisIntermediateFieldNumberField29

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs2936
open MvPolynomial

section Endomorphism
variable {W : Type} [AddCommGroup W] (H : AddSubgroup W) {g : Module.End ℤ W}

theorem aux_mem_lem_2469 (hg : ∀ h ∈ H, g h ∈ H) (n : ℕ) {h : W} (hh : h ∈ H) : (g ^ n) h ∈ H := by
  induction n with
  | zero => simpa using hh
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact hg _ ih

theorem poly_aeval_mem_lem (hg : ∀ h ∈ H, g h ∈ H) (p : Polynomial ℤ) {h : W} (hh : h ∈ H) :
    Polynomial.aeval g p h ∈ H := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply]; exact H.add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    exact H.zsmul_mem (aux_mem_lem_2469 H hg n hh) a

theorem aux_eq_lem_13203 {x : W} (h : g x = x) (n : ℕ) : (g ^ n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Module.End.mul_apply, h, ih]

theorem finset_sum_mem_lem_31 (hg : ∀ h ∈ H, g h ∈ H) {x c : W} (hx : g x - x - c ∈ H) (N : ℕ) :
    (g ^ N) x - x - ∑ i ∈ Finset.range N, (g ^ i) c ∈ H := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (g ^ (N + 1)) x - x - ∑ i ∈ Finset.range (N + 1), (g ^ i) c =
        (g ^ N) (g x - x - c) + ((g ^ N) x - x - ∑ i ∈ Finset.range N, (g ^ i) c) := by
      rw [Finset.sum_range_succ, pow_succ, Module.End.mul_apply, map_sub, map_sub]
      abel
    rw [e]
    exact H.add_mem (aux_mem_lem_2469 H hg N hx) ih

theorem aux_mem_lem_2039 (hg : ∀ h ∈ H, g h ∈ H) {x x₀ c : W} (hx : g x - x - c ∈ H) (hx₀ : g x₀ - x₀ - c ∈ H)
    {N : ℕ} (hN : (g ^ N) x₀ = x₀) : (g ^ N) x - x ∈ H := by
  convert H.sub_mem (finset_sum_mem_lem_31 H hg hx N) (finset_sum_mem_lem_31 H hg hx₀ N) using 1
  rw [hN]
  abel

theorem aux_mem_lem_588 (hg : ∀ h ∈ H, g h ∈ H) {x : W} {M : ℕ} (hx : (g ^ M) x - x ∈ H) (k : ℕ) :
    (g ^ (M * k)) x - x ∈ H := by
  have h := finset_sum_mem_lem_31 H (fun h hh => aux_mem_lem_2469 H hg M hh) (x := x) (c := 0) (by simpa using hx) k
  simpa [← pow_mul] using h

theorem mem_of_poly_aeval_lem_5 (hg : ∀ h ∈ H, g h ∈ H) {Φ a b : Polynomial ℤ} {M : ℕ} {R : ℤ}
    (hab : a * Φ + b * (Polynomial.X ^ M - 1) = Polynomial.C R) {u : W} (h₁ : Polynomial.aeval g Φ u ∈ H)
    (h₂ : (g ^ M) u - u ∈ H) : R • u ∈ H := by
  have e := congrArg (fun p => Polynomial.aeval g p u) hab
  simp only [map_add, map_mul, map_sub, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
    LinearMap.add_apply, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
    Module.algebraMap_end_apply] at e
  rw [← e]
  exact H.add_mem (poly_aeval_mem_lem H hg a h₁) (by rw [← map_sub]; exact poly_aeval_mem_lem H hg b h₂)

end Endomorphism

variable (S : AuxNs1802)

theorem aux_nonempty_lem_85 {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    {P : S.G.AuxStruct13 K} {A : Set (S.G.AuxStruct13 S.E)} (h : S.auxDef_7163 P A) : A.Nonempty := by
  by_contra hA
  rw [Set.not_nonempty_iff_eq_empty] at hA
  obtain ⟨o, -, ho⟩ := (AuxNs3590.AuxStruct13.aux_lem_21389 P).aux_lem_175
  apply ho
  have := h.2 (X o) 1 (isHomogeneous_X _ _) (by simp [hA])
  simpa using this

theorem eq_of_alg_hom_lem_229 (τ : S.E ≃ₐ[S.k] S.E) (p : S.G.AuxStruct13 S.E) : S.aux_sym_47 τ⁻¹ (S.aux_sym_47 τ p) = p := by
  rw [← Module.End.mul_apply, ← S.aux_sym_10662, inv_mul_cancel, S.aux_sym_324, Module.End.one_apply]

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

end AuxNs2936

open AuxNs2936 in
theorem aux_lem_15303 : AuxNs2936 := by
  intro hCE hSC aux_sym_9857 h_step_28147 hGE h_step_50127 aux_sym_8794 h_step_3064 h_step_35176 S K _ _ _ _ P h_step_30207 hgen Γ₀ h_step_34017 h_step_39047 c hc c' hc'
  classical
  obtain ⟨hclosed, -⟩ := hSC S K P hgen
  obtain ⟨S₀, h_step_11691⟩ := hCE S (S.aux_sym_9847 P) hclosed
  obtain ⟨n₀, hn₀, h_step_4433⟩ := h_step_11691.aux_ne_zero_lem_470
  obtain ⟨h_step_50518, -, h_step_17344, -⟩ := h_step_11691
  obtain ⟨F₁, hF₁, h_step_54564, h_step_19135⟩ := aux_sym_9857 S K P
  obtain ⟨F₂, hF₂, h_step_47270⟩ := h_step_3064 S K P hgen
  haveI := hF₁; haveI := hF₂
  obtain ⟨F, A, Φ, h_step_32963, hF, hA, h_step_15855, hΦ, σ, hσ, hτ⟩ :=
    aux_sym_8794 S K P h_step_30207 hgen Γ₀ h_step_34017 h_step_39047 (F₁ ⊔ F₂) inferInstance
  have h_step_46062 : F.fixingSubgroup ≤ F₁.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_left.trans h_step_32963)
  have h_step_37264 : F.fixingSubgroup ≤ F₂.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_right.trans h_step_32963)
  have aux_sym_3593 : ∀ h ∈ S.aux_sym_9847 P, S.aux_sym_47 σ h ∈ S.aux_sym_9847 P := fun h hh =>
    mem_of_alg_hom_subgroup_lem S P F₁.fixingSubgroup h_step_54564 (h_step_46062 hσ) hh
  have h_step_6692 : Φ ≠ 0 := by
    rintro rfl
    obtain ⟨a, b, R, hR, h⟩ := hΦ 1 one_ne_zero
    have h1 := congrArg (Polynomial.eval 1) h
    have h2 : (0 : ℤ) = R := by simpa using h1
    exact hR h2.symm
  have hper : ∀ B ⊆ A, S.auxDef_7163 P B → ∃ M : ℕ, M ≠ 0 ∧ ∃ B' ⊆ B, S.auxDef_7163 P B' ∧
      ∀ t ∈ B', (S.aux_sym_47 σ ^ M) t - t ∈ S.aux_sym_9847 P := by
    intro B hBA hB
    have hrel : ∀ t ∈ B, Polynomial.aeval (S.aux_sym_47 σ) (Φ * (Polynomial.X - Polynomial.C 1)) t ∈ S.aux_sym_9847 P := by
      intro t ht
      have e : Polynomial.aeval (S.aux_sym_47 σ) (Polynomial.X - Polynomial.C 1 : Polynomial ℤ) t = S.aux_sym_47 σ t - t := by simp
      rw [map_mul, Module.End.mul_apply, e]
      exact ((hτ σ hσ).2 t (hBA ht)).2
    obtain ⟨j, c₀, hj, hB'⟩ := h_step_47270 σ (h_step_37264 hσ) _ (mul_ne_zero h_step_6692 (Polynomial.X_sub_C_ne_zero 1)) B hB hrel
    obtain ⟨t₀, ht₀⟩ := aux_nonempty_lem_85 S hB'
    obtain ⟨N, hN, h_step_55571⟩ := S.ne_zero_of_alg_hom_lem_14 σ t₀
    refine ⟨j * N, mul_ne_zero hj hN, _, fun t ht => ht.1, hB', fun t ht => ?_⟩
    have h_step_9107 : ∀ h ∈ S.aux_sym_9847 P, (S.aux_sym_47 σ ^ j) h ∈ S.aux_sym_9847 P := fun h hh => aux_mem_lem_2469 _ aux_sym_3593 j hh
    have hfix : ((S.aux_sym_47 σ ^ j) ^ N) t₀ = t₀ := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact aux_eq_lem_13203 h_step_55571 j
    rw [pow_mul]
    exact aux_mem_lem_2039 _ h_step_9107 ht.2 ht₀.2 hfix
  have h_step_30331 : ∀ t ∈ A, ∃ n : ℕ, n ≠ 0 ∧ ∀ τ ∈ F.fixingSubgroup, n • (S.aux_sym_47 τ t - t) = 0 := by
    intro t ht
    obtain ⟨n, hn, hnt⟩ := h_step_15855 t ht
    refine ⟨n, hn, fun τ hτ' => ?_⟩
    rw [smul_sub, ← map_nsmul, (hτ τ hτ').1 _ hnt, sub_self]
  let ord : (S.E ≃ₐ[S.k] S.E) → S.G.AuxStruct13 S.E → ℕ := fun τ t =>
    addOrderOf (QuotientAddGroup.mk (s := S.aux_sym_9847 P) (S.aux_sym_47 τ t - t))
  have h_step_3258 : ∀ t ∈ A, ∃ n : ℕ, ∀ τ ∈ F.fixingSubgroup, 0 < ord τ t ∧ ord τ t ≤ n := by
    intro t ht
    obtain ⟨n, hn, h⟩ := h_step_30331 t ht
    refine ⟨n, fun τ hτ' => ?_⟩
    have hz : n • (QuotientAddGroup.mk (s := S.aux_sym_9847 P) (S.aux_sym_47 τ t - t)) = 0 := by
      rw [← QuotientAddGroup.mk_nsmul, h τ hτ', QuotientAddGroup.mk_zero]
    exact ⟨IsOfFinAddOrder.addOrderOf_pos (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, hz⟩),
      addOrderOf_le_of_nsmul_eq_zero (Nat.pos_of_ne_zero hn) hz⟩
  have hmax : ∀ t ∈ A, ∃ τ ∈ F.fixingSubgroup, ∀ τ' ∈ F.fixingSubgroup, ord τ' t ≤ ord τ t := by
    intro t ht
    obtain ⟨n, hn⟩ := h_step_3258 t ht
    let V : Set ℕ := {m | ∃ τ ∈ F.fixingSubgroup, ord τ t = m}
    have aux_sym_8036 : V.Nonempty := ⟨_, 1, one_mem _, rfl⟩
    have hbdd : BddAbove V := ⟨n, by rintro _ ⟨τ, hτ', rfl⟩; exact (hn τ hτ').2⟩
    obtain ⟨τ, hτ', heq⟩ := Nat.sSup_mem aux_sym_8036 hbdd
    exact ⟨τ, hτ', fun τ' h_step_45830 => heq ▸ le_csSup hbdd ⟨τ', h_step_45830, rfl⟩⟩
  choose! h_step_35649 h_step_16332 h_step_5112 using hmax
  obtain ⟨M₁, hM₁, A₁, h_step_50383, hA₁, h_step_9920⟩ := hper A subset_rfl hA
  let A' : Set (S.G.AuxStruct13 S.E) := (fun t => S.aux_sym_47 (h_step_35649 t) t) '' A₁
  have h_step_16422 : A' ⊆ A := by
    rintro _ ⟨t, ht, rfl⟩
    exact ((hτ _ (h_step_16332 t (h_step_50383 ht))).2 t (h_step_50383 ht)).1
  have hA' : S.auxDef_7163 P A' :=
    ⟨h_step_16422.trans hA.1, h_step_19135 A₁ A' hA₁.2 fun p hp => ⟨h_step_35649 p, h_step_46062 (h_step_16332 p (h_step_50383 hp)), p, hp, rfl⟩⟩
  obtain ⟨M₂, hM₂, A₂, h_step_15792, hA₂, h_step_54003⟩ := hper A' h_step_16422 hA'
  let A₃ : Set (S.G.AuxStruct13 S.E) := {t ∈ A₁ | S.aux_sym_47 (h_step_35649 t) t ∈ A₂}
  have h_step_6807 : S.auxDef_7163 P A₃ := by
    refine ⟨fun t ht => hA.1 (h_step_50383 ht.1), h_step_19135 A₂ A₃ hA₂.2 fun p hp => ?_⟩
    obtain ⟨s, hs, rfl⟩ := h_step_15792 hp
    refine ⟨(h_step_35649 s)⁻¹, h_step_46062 (inv_mem (h_step_16332 s (h_step_50383 hs))), ?_⟩
    rw [eq_of_alg_hom_lem_229]
    exact ⟨hs, hp⟩
  obtain ⟨a, b, R, hR, hab⟩ := hΦ (M₁ * M₂) (mul_ne_zero hM₁ hM₂)
  have h_step_16104 : ∀ t ∈ A₃, R • (S.aux_sym_47 (h_step_35649 t) t - t) ∈ S.aux_sym_9847 P := by
    intro t ht
    have htA := h_step_50383 ht.1
    refine mem_of_poly_aeval_lem_5 _ aux_sym_3593 hab ((hτ _ (h_step_16332 t htA)).2 t htA).2 ?_
    have h1 := aux_mem_lem_588 _ aux_sym_3593 (h_step_9920 t ht.1) M₂
    have h2 := aux_mem_lem_588 _ aux_sym_3593 (h_step_54003 _ ht.2) M₁
    rw [mul_comm M₂] at h2
    rw [map_sub]
    convert (S.aux_sym_9847 P).sub_mem h2 h1 using 1
    abel
  have h_step_34820 : ∀ t ∈ A₃, ∀ τ ∈ F.fixingSubgroup, R.natAbs.factorial • (S.aux_sym_47 τ t - t) ∈ S.aux_sym_9847 P := by
    intro t ht τ hτ'
    have htA := h_step_50383 ht.1
    have hdvd : ord (h_step_35649 t) t ∣ R.natAbs := by
      refine Int.natCast_dvd.1 (addOrderOf_dvd_iff_zsmul_eq_zero.2 ?_)
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
      exact h_step_16104 t ht
    have hle := (h_step_5112 t htA τ hτ').trans (Nat.le_of_dvd (Int.natAbs_pos.2 hR) hdvd)
    obtain ⟨n, hn⟩ := h_step_3258 t htA
    have h := addOrderOf_dvd_iff_nsmul_eq_zero.1 (Nat.dvd_factorial (hn τ hτ').1 hle)
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h
  obtain ⟨T₃, hT₃⟩ := hGE S
  obtain ⟨h_step_29162, h_step_32556⟩ := h_step_30207
  obtain ⟨g, hg⟩ := h_step_34017
  choose aux_sym_9350 h_step_41157 using fun γ : S.G.AuxStruct13 S.E => (AuxNs3590.AuxStruct13.aux_lem_21389 γ).aux_lem_175
  let T : Finset S.E := T₃ ∪ h_step_29162.image (algebraMap S.k S.E) ∪
    g.biUnion fun γ => Finset.univ.image fun l => γ.1.rep l / γ.1.rep (aux_sym_9350 γ)
  have hint : ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) → ∀ x : S.G.AuxStruct13 S.E,
      (∃ n : ℕ, n ≠ 0 ∧ n • x ∈ Γ₀) → ∀ m : ℕ, S.Integral O (m • x) := by
    intro O h_step_21574 x hx m
    have h_step_40776 : ∀ t ∈ T₃, t ∈ O := fun t ht => h_step_21574 t (Finset.mem_union_left _ (Finset.mem_union_left _ ht))
    have hT₄ : ∀ t ∈ h_step_29162, algebraMap S.k S.E t ∈ O := fun t ht =>
      h_step_21574 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)))
    have h_step_6669 : ∀ γ ∈ g, ∀ l, γ.1.rep l / γ.1.rep (aux_sym_9350 γ) ∈ O := fun γ hγ l =>
      h_step_21574 _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨γ, hγ, Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩⟩))
    obtain ⟨H, -, hH, -, -⟩ := h_step_50127 S O (hT₃ O h_step_40776)
    have h_step_14267 : ∀ γ ∈ (g : Set (S.G.AuxStruct13 S.E)), γ ∈ H := fun γ hγ =>
      (hH γ).2 ((aux_iff_lem_613 S O γ).2 ⟨_, AuxNs3590.AuxStruct13.aux_lem_21389 γ, aux_sym_9350 γ, (h_step_41157 γ).1, (h_step_41157 γ).2, h_step_6669 γ hγ⟩)
    have h_step_36701 : Γ₀ ≤ H := by rw [← hg]; exact (AddSubgroup.closure_le H).2 h_step_14267
    obtain ⟨n, hn, hnx⟩ := hx
    obtain ⟨y, hy, o, ho, hyo, hyr⟩ := (aux_iff_lem_613 S O _).1 ((hH _).1 (h_step_36701 hnx))
    have h_step_17582 : S.Integral O x := (aux_iff_lem_613 S O x).2 ⟨_, AuxNs3590.AuxStruct13.aux_lem_21389 x,
      h_step_32556 S.E O hT₄ n x _ y hn (AuxNs3590.AuxStruct13.aux_lem_21389 x) hy ⟨o, ho, hyo, hyr⟩⟩
    exact (hH _).1 (H.nsmul_mem ((hH x).2 h_step_17582) m)
  have hR' : n₀ * R.natAbs.factorial ≠ 0 := mul_ne_zero hn₀ (Nat.factorial_ne_zero _)
  have h_step_14026 : S.AuxNs5559 P P := by
    refine h_step_35176 _ hR' S K P hgen S₀ h_step_50518 h_step_17344 F hF T A₃ h_step_6807 fun x hx => ⟨fun τ hτ' => ?_, fun O hO =>
      hint O hO x (h_step_15855 x (h_step_50383 hx.1)) _⟩
    rw [map_nsmul, ← smul_sub, mul_smul]
    exact h_step_4433 _ (h_step_34820 x hx τ hτ')
  exact h_step_28147 S K K P P hgen h_step_14026 c hc c' hc'

end AuxNs3019.AuxNs3294
