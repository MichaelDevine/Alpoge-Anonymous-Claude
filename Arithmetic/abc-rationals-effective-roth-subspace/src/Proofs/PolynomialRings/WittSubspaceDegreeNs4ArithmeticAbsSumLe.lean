import Proofs.WittSubspace.WittSubspaceDegreeNs4BallWittTeichmullerCoeff
import Proofs.PolynomialRings.WittSubspaceDegreeNs4WittSubspace10
import Proofs.PolynomialRings.WittSubspaceDegreeNs4TwistProdEq384
import Proofs.WittSubspace.WittSubspaceDegreeNs4WittEq98
import Proofs.CombinatoricsGraph.WittSubspaceDegreeNs4Sum186
import Proofs.WittSubspace.WittSubspaceDegreeNs4AbsPred46
import Proofs.WittSubspace.WittSubspaceDegreeNs4WittSubspace906
import Proofs.MatrixLinear.ExplicitBoundsFinrankSumLe

noncomputable section

namespace ExplicitBounds.WittSubspaceDegreeNs4


open WittJetPolynomials MvPolynomial

section h_step_hyp_27338

variable (p : ℕ) [Fact p.Prime] {s : ℕ} (m l c w₀ : ℕ)

private theorem abs_sum_le_lem_182 (y : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | IsAbsLePred2 p l y w₀ b ∧ ¬ IsAbsLePred2 p l (y - 1) w₀ b}.Finite :=
  (card_ncard_abs_le_lem_4 p s m w₀).subset fun _ h => h.1.2.1

private theorem abs_sum_le_lem_220 (e : (Fin s → ℤ) × Fin s) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b ≤ w₀ ∧
      (l + c + ∑ i, (e.1 i).natAbs) * p ^ m < Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p e.2)
          b}.Finite :=
  (card_ncard_abs_le_lem_4 p s m w₀).subset fun _ h => h.1

private def polynomialRingsDef_296 (s : ℕ) : Finset (Σ _ : ℕ, Fin s × Fin m →₀ ℕ) :=
  (Finset.Ioc c (w₀ + l)).sigma fun y => (abs_sum_le_lem_182 p m l w₀ y).toFinset

private def IsPolynomialRingsLePred168 (s w₀ : ℕ) : Finset (Fin s → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(w₀ : ℤ)) w₀

private def IsSumLePred108 (s : ℕ) : Finset (Σ _ : (Fin s → ℤ) × Fin s, Fin s × Fin m →₀ ℕ) :=
  (IsPolynomialRingsLePred168 s w₀ ×ˢ Finset.univ).sigma fun e => (abs_sum_le_lem_220 p m l c w₀ e).toFinset

variable {m l c w₀}

private theorem card_le_lem_104 {e : Fin s → ℤ} {i₀ : Fin s} {b : Fin s × Fin m →₀ ℕ}
    (hb : Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150 p) b ≤ w₀)
    (h : (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i₀) b) :
    e ∈ IsPolynomialRingsLePred168 s w₀ := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have h₁ := (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos m)).trans_lt
    (h.trans_le ((witt_subspace_le_lem_988 (sum_le_lem_420 p i₀) b).trans hb))
  have h₂ := Finset.single_le_sum (f := fun i => (e i).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  omega

private theorem ncard_abs_sum_lt_lem_2 (F : ℕ → ℕ) :
    ∑ x ∈ polynomialRingsDef_296 p m l c w₀ s, F x.1 = ∑ᶠ (y : ℕ) (_ : c < y),
      {b : Fin s × Fin m →₀ ℕ | IsAbsLePred2 p l y w₀ b ∧ ¬ IsAbsLePred2 p l (y - 1) w₀ b}.ncard * F y := by
  rw [finsum_cond_eq_sum_of_cond_iff (t := Finset.Ioc c (w₀ + l)), polynomialRingsDef_296,
    Finset.sum_sigma]
  · exact Finset.sum_congr rfl fun y _ => by
      rw [Set.ncard_eq_toFinset_card _ (abs_sum_le_lem_182 p m l w₀ y), ← smul_eq_mul,
        ← Finset.sum_const]
  · intro y hy
    obtain ⟨b, hb, hb'⟩ := Set.nonempty_of_ncard_ne_zero (left_ne_zero_of_mul hy)
    refine ⟨fun h => Finset.mem_Ioc.2 ⟨h, ?_⟩, fun h => (Finset.mem_Ioc.1 h).1⟩
    by_contra hle
    exact hb' (witt_subspace_prop_lem_294 p l (by omega) (witt_subspace_prop_lem_606 p l hb.2.1))

private theorem ncard_abs_sum_le_lem_6 (F : ℕ) : ∑ _x ∈ IsSumLePred108 p m l c w₀ s, F =
    ∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s), {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (WittSubspaceNs940.wittSubspaceDef_150
        p) b ≤ w₀ ∧
      (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i₀) b}.ncard *
          F := by
  simp only [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset (s := IsPolynomialRingsLePred168 s w₀), IsSumLePred108, Finset.sum_sigma,
    Finset.sum_product]
  · exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by
      rw [Set.ncard_eq_toFinset_card _ (abs_sum_le_lem_220 p m l c w₀ (e, i)), Finset.sum_const,
        smul_eq_mul]
  · intro e he
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    obtain ⟨b, hb, hb'⟩ := Set.nonempty_of_ncard_ne_zero (left_ne_zero_of_mul hi)
    exact card_le_lem_104 p hb hb'

end h_step_hyp_27338

section Arithmetic

private theorem witt_subspace_le_lem_1206 {s g T r c y : ℕ} (hr : r + 1 ≤ s) (h_mem_hyp_4048 : c ≤ y) :
    s * T + r * (25 * g * s * c * T) + 25 * g * s * y * T ≤ s * T + 25 * g * s ^ 2 * y * T := by
  have h₁ : r * (25 * g * s * c * T) ≤ r * (25 * g * s * y * T) := by gcongr
  have h₂ : (r + 1) * (25 * g * s * y * T) ≤ s * (25 * g * s * y * T) := by gcongr
  nlinarith

private theorem witt_subspace_le_lem_1146 {s g T y : ℕ} (hs : 0 < s) (hg : 0 < g) (hT : 0 < T) (hy : 0 < y) :
    s * T + 25 * g * s ^ 2 * y * T + 1 ≤ 52 * g * s ^ 2 * y * T := by
  have h₁ : 1 ≤ g * s * y := Nat.mul_pos (Nat.mul_pos hg hs) hy
  have h₂ : 1 ≤ s * T := Nat.mul_pos hs hT
  have : s * T ≤ g * s * y * (s * T) := Nat.le_mul_of_pos_left _ h₁
  nlinarith [Nat.mul_pos h₁ h₂]

private theorem witt_subspace_le_lem_118 {s g T r c : ℕ} (hr : r ≤ s) (hg : 0 < g) (hc : 0 < c) :
    s * T + r * (25 * g * s * c * T) + s * c * T ≤ 27 * g * s ^ 2 * c * T := by
  have h₁ : s * T ≤ s * c * T := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hc)
  have h₂ : r * (25 * g * s * c * T) ≤ s * (25 * g * s * c * T) := Nat.mul_le_mul_right _ hr
  have h₃ : s * c * T ≤ g * s ^ 2 * c * T := by
    have : s ≤ g * s ^ 2 := (Nat.le_self_pow two_ne_zero s).trans (Nat.le_mul_of_pos_left _ hg)
    gcongr
  nlinarith

end Arithmetic

theorem prime_eq_lem_28 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    WittSubspaceNs940.IsCardLePred116 p K := by
  classical
  intro s g H l c' B R _ _ _ Φ 𝒯 hs hg hH hp hc m c
  have hB : 0 < Fintype.card B := Fintype.card_pos_iff.2 ⟨𝒯.root⟩
  obtain ⟨w₀, hw⟩ := combinatorics_graph_prop_lem_1568 p s g (Fintype.card B * H) l c' hs hg
    (Nat.mul_pos hB hH) hp (by rwa [← mul_assoc])
  have c0 : 0 < c := by
    refine Nat.mul_pos four_pos (Nat.pos_of_ne_zero fun h => ?_)
    rw [h, pow_zero, Nat.lt_one_iff] at hc
    exact absurd hc (by positivity)
  have MatrixLinearNs2180 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  choose h_eq_hyp_66 h_tendsto_hyp_12 h_eq_hyp_5496 using
      fun β (h : β ≠ 𝒯.root) => witt_prop_lem_26 (m := m) (𝒯.exchange β h) hg
  obtain ⟨η, hη⟩ : ∃ η : B → Fin m → WittSubspaceNs940.mvpolyPolyDef_128 R s m, ∀ β h, η β = h_eq_hyp_66 β h :=
    ⟨fun β => if h : β = 𝒯.root then 0 else h_eq_hyp_66 β h, fun β h => by simp [h]⟩
  have abs_eq_fld_2 : {b : Fin s × Fin m →₀ ℕ | IsAbsLePred2 p l c w₀ b}.Finite :=
    (card_ncard_abs_le_lem_4 p s m w₀).subset fun _ h => h.2.1
  choose L hL using fun β => witt_subspace_eq_lem_1890 𝒯 η (l * p ^ m) (𝒯.depth β) β
  obtain ⟨E, hE⟩ : ∃ E : B → (abs_eq_fld_2.toFinset × (Fin s → Fin (p ^ m + 1)) → K) →ₗ[K]
      WittSubspaceNs940.mvpolyPolyDef_128 R s m,
      ∀ β u, E β u = IsAbsPropPred46 p K 𝒯 η (l * p ^ m)
        (prodDef_158 K abs_eq_fld_2.toFinset (p ^ m) (𝒯.ξ 𝒯.root) u) (𝒯.depth β) β :=
    ⟨fun β => (L β).restrictScalars K ∘ₗ prodDef_158 K abs_eq_fld_2.toFinset (p ^ m) (𝒯.ξ 𝒯.root),
      fun β u => (hL β _).symm⟩
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : B → (Fin s → ℤ) × Fin s → WittSubspaceNs940.mvpolyPolyDef_128 R s m →ₗ[R]
      WittSubspaceNs940.mvpolyPolyDef_128 R s m, ∀ β e Q,
      Z β e Q = WittSubspaceNs940.prime_prop_lem_6 p R m e.1 e.2 (prodDef_146 p (𝒯.ξ β) (𝒯.val_fld_48 β) (l * p ^ m) Q) :=
    ⟨fun β e => (WittSubspaceNs940.prime_prop_lem_6 p R m e.1 e.2).toLinearMap ∘ₗ
      LinearMap.mulLeft R (C ((∏ i, 𝒯.val_fld_48 β i) ^ (l * p ^ m))) ∘ₗ
      (aeval fun v : Fin s × Fin m => (C (𝒯.ξ β v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v :
        WittSubspaceNs940.mvpolyPolyDef_128 R s m)).toLinearMap, fun _ _ _ => rfl⟩
  let CoreArithmeticNs3170 := fun u β => (∀ b ∈ (E β u).support, IsAbsLePred2 p l c w₀ b) ∧
    ∀ b, (E β u).coeff b ∈ Φ.space (s * p ^ m + 𝒯.depth β * (25 * g * s * c * p ^ m))
  have pre : ∀ u β, (∀ β', 𝒯.depth β' < 𝒯.depth β → CoreArithmeticNs3170 u β') → PolynomialRingsNs1934 (WittSubspaceNs940.wittSubspaceDef_150 p) w₀ (E β
      u) ∧
      (∀ y ≥ c, ∀ b, IsAbsLePred2 p l y w₀ b →
        (E β u).coeff b ∈ Φ.space (s * p ^ m + 25 * g * s ^ 2 * y * p ^ m)) ∧
      ∀ b, IsAbsLePred2 p l c w₀ b →
        (E β u).coeff b ∈ Φ.space (s * p ^ m + 𝒯.depth β * (25 * g * s * c * p ^ m)) := by
    intro u β ih
    by_cases h : β = 𝒯.root
    · have co := coeff_eq_zero_lem_194 K Φ abs_eq_fld_2.toFinset (p ^ m) (fun i => (𝒯.inv 𝒯.root i).2.1) u
      rw [h, hE, witt_subspace_ne_lem_46]
      exact ⟨fun b hb => (abs_eq_fld_2.mem_toFinset.1
          (not_not.1 fun hA => mem_support_iff.1 hb ((co b).2 hA))).2.1,
        fun y _ b _ => Φ.mono (Nat.le_add_right _ _) (co b).1,
        fun b _ => Φ.mono (Nat.le_add_right _ _) (co b).1⟩
    · obtain ⟨lt, hi, -⟩ := 𝒯.step β h
      obtain ⟨e₁, e₂⟩ := polynomial_rings_prop_of_supp_lem_8 Φ (𝒯.pos β) (η β) _
        (witt_subspace_eq_lem_1378 (𝒯.exchange β h)) (submodule_mem_lem_376 _ hg) (submodule_mem_lem_330 _ hg)
        (by simpa only [hη β h, hi] using h_tendsto_hyp_12 β h) (ih _ lt).1 (ih _ lt).2
      rw [hE, witt_subspace_eq_lem_750 𝒯 η _ _ h, ← hE]
      refine ⟨e₁, fun y hy b hb => Φ.mono (witt_subspace_le_lem_1206 (lt.trans_le (𝒯.depth_le β)) hy)
        (e₂ y hy b hb), fun b hb => Φ.mono ?_ (e₂ c le_rfl b hb)⟩
      rw [add_assoc, ← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _
  have good : ∀ u r β, 𝒯.depth β < r → (∀ β', 𝒯.depth β' < r →
      ∀ x ∈ polynomialRingsDef_296 p m l c w₀ s, (E β' u).coeff x.2 = 0) → CoreArithmeticNs3170 u β := by
    intro u r
    induction r with
    | zero => exact fun β h => absurd h (Nat.not_lt_zero _)
    | succ r ih =>
      intro β hβ core_arithmetic_eq_lem_15176
      obtain ⟨p₁, -, p₃⟩ := pre u β fun β' h => ih β' (by omega) fun β'' h' => core_arithmetic_eq_lem_15176 β'' (by omega)
      have sh : ∀ b ∈ (E β u).support, IsAbsLePred2 p l c w₀ b := fun b hb => by
        by_contra hn
        obtain ⟨y, y₁, y₂, y₃⟩ := card_le_lem_1018 p l (p₁ b hb) hn
        exact mem_support_iff.1 hb (core_arithmetic_eq_lem_15176 β hβ ⟨y, b⟩
          (Finset.mem_sigma.2 ⟨Finset.mem_Ioc.2 ⟨y₁, y₂⟩, (Set.Finite.mem_toFinset _).2 y₃⟩))
      refine ⟨sh, fun b => ?_⟩
      by_cases hb : b ∈ (E β u).support
      · exact p₃ b (sh b hb)
      · rw [notMem_support_iff.1 hb]
        exact zero_mem _
  have twist := fun u β (h : CoreArithmeticNs3170 u β) =>
    coeff_mem_of_supp_lem Φ (𝒯.ξ β) (𝒯.val_fld_48 β) (E β u) (𝒯.inv β) h.1 h.2
  have small : ∀ u β, CoreArithmeticNs3170 u β → ∀ b, (prodDef_146 p (𝒯.ξ β) (𝒯.val_fld_48 β) (l * p ^ m) (E β u)).coeff b ∈
      Φ.space (27 * g * s ^ 2 * c * p ^ m) := fun u β h b =>
    Φ.mono (witt_subspace_le_lem_118 (𝒯.depth_le β) hg c0) ((twist u β h).2.1 b)
  obtain ⟨u, u0, hu⟩ := matrix_linear_exists_of_finrank_submodule_lem_6 (R := R)
    (ι := B × (polynomialRingsDef_296 p m l c w₀ s ⊕ IsSumLePred108 p m l c w₀ s))
    (fun n => n.2.elim (fun _ => 𝒯.depth n.1) fun _ => s + 1)
    (fun n => n.2.elim (fun x => (lcoeff R x.1.2).restrictScalars K ∘ₗ E n.1)
      fun x => (lcoeff R x.1.2 ∘ₗ Z n.1 x.1.1).restrictScalars K ∘ₗ E n.1)
    (fun n => Φ.space (n.2.elim (fun x => s * p ^ m + 25 * g * s ^ 2 * x.1.1 * p ^ m)
      fun _ => 27 * g * s ^ 2 * c * p ^ m))
    (fun n => (Φ.finite _).1)
    (by
      rintro ⟨β, x | x⟩ u core_arithmetic_eq_lem_15176
      · obtain ⟨x₁, x₂⟩ := Finset.mem_sigma.1 x.2
        exact (pre u β fun β' h => good u _ β' h fun β'' h' x hx =>
          core_arithmetic_eq_lem_15176 (β'', .inl ⟨x, hx⟩) h').2.1 _
          (Finset.mem_Ioc.1 x₁).1.le _ ((Set.Finite.mem_toFinset _).1 x₂).1
      · have := (submodule_coeff_mem_of_prime_lem p K s m R x.1.1.1 x.1.1.2 _).2.1 _
          (small u β (good u (s + 1) β (Nat.lt_succ_of_le (𝒯.depth_le β))
            fun β'' h' x hx => core_arithmetic_eq_lem_15176 (β'', .inl ⟨x, hx⟩) h')) x.1.2
        rwa [← IsConvexMeasureExistsPred82] at this)
    (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Set.ncard_eq_toFinset_card _ abs_eq_fld_2]
      refine lt_of_le_of_lt ?_ hw
      rw [← ncard_abs_sum_lt_lem_2 p fun y => (52 * g * s ^ 2 * y * p ^ m) ^ s,
        ← ncard_abs_sum_le_lem_6 p, Fintype.sum_prod_type, mul_assoc (Fintype.card B)]
      refine (Finset.sum_le_card_nsmul _ _ _ fun β _ => ?_).trans_eq (smul_eq_mul _ _)
      rw [Fintype.sum_sum_type, mul_add H, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_coe_sort (polynomialRingsDef_296 p _ l _ w₀ s),
        ← Finset.sum_coe_sort (IsSumLePred108 p _ l _ w₀ s)]
      refine Nat.add_le_add (Finset.sum_le_sum fun x _ => (Φ.finite _).2.trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
        (Finset.sum_le_sum fun x _ => (Φ.finite _).2.trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
      · exact witt_subspace_le_lem_1146 hs hg MatrixLinearNs2180 (c0.trans (Finset.mem_Ioc.1 (Finset.mem_sigma.1 x.2).1).1)
      · have : 0 < g * s ^ 2 * c * p ^ m := by positivity
        change 27 * g * s ^ 2 * c * p ^ m + 1 ≤ 52 * g * s ^ 2 * c * p ^ m
        linarith)
  have all : ∀ β, CoreArithmeticNs3170 u β := fun β =>
    good u (s + 1) β (Nat.lt_succ_of_le (𝒯.depth_le β)) fun β' _ x hx => hu (β', .inl ⟨x, hx⟩)
  obtain ⟨⟨a, -⟩, -⟩ := Function.ne_iff.1 u0
  have hw₀ := witt_subspace_le_lem_344 p l (abs_eq_fld_2.mem_toFinset.1 a.2)
  refine ⟨wittSubspaceDef_184 K _ _ u, fun β => prodDef_146 p (𝒯.ξ β) (𝒯.val_fld_48 β) (l * p ^ m) (E β u),
    witt_subspace_ne_zero_lem_46 K _ _ u0, witt_subspace_mem_of_prime_lem_16 K p (fun b hb i => ?_) u,
    fun β => ⟨small u β (all β), fun b hb => ((twist u β (all β)).1 b hb).trans hw₀,
      fun e i₀ b hb => ?_⟩, fun A _ _ z β => ?_⟩
  · have h := (abs_le.1 ((abs_eq_fld_2.mem_toFinset.1 hb).1 i)).2
    have : ((Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b : ℕ) : ℤ) ≤ (((l + c) * p ^ m : ℕ) : ℤ) :=
        by
      push_cast
      linarith
    exact_mod_cast this
  · by_contra hlt
    have h₁ := (submodule_coeff_mem_of_prime_lem p K s m R e i₀ _).1 _ (twist u β (all β)).1 b hb
    have h₂ := hu (β, .inr ⟨⟨(e, i₀), b⟩, Finset.mem_sigma.2 ⟨Finset.mem_product.2
      ⟨card_le_lem_104 p h₁ (not_le.1 hlt), Finset.mem_univ _⟩,
        (Set.Finite.mem_toFinset _).2 ⟨h₁, not_le.1 hlt⟩⟩⟩)
    exact mem_support_iff.1 hb ((congrArg (·.coeff b) (IsConvexMeasureExistsPred82 β (e, i₀) (E β u))).symm.trans h₂)
  · rw [coeff_eq_of_witt_prime_lem_6 K p _ _ (𝒯.ξ 𝒯.root) z.f _ (z.coeff_zero 𝒯.root),
      witt_subspace_prop_of_witt_coeff_lem_26 𝒯 η (l * p ^ m)
        (fun β h => by rw [hη β h]; exact h_eq_hyp_5496 β h) _ A z β, ← hE,
      (twist u β (all β)).2.2 A z.f.toRingHom, map_mul, mul_pow, mul_assoc]
    rfl

end ExplicitBounds.WittSubspaceDegreeNs4
