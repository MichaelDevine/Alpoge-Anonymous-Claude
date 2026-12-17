import Proofs.WittVector.WittMvpolyMatrix91
import Proofs.WittVector.WittMvpolyLocalization3

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)

section Graded
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

private def AuxNs427 (Φ : ℤ → Submodule K S) (ω : (aux_sym_384 fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (AuxStruct4 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

private def aux_sym_223 (Φ : ℤ → Submodule K S) (ω : (aux_sym_384 fun _ : κ => m + 1) → ℤ) : Prop :=
  (∀ γ (a b : WittVector p (AuxStruct4 S fun _ : κ => m + 1)), AuxNs427 Φ ω γ a → AuxNs427 Φ ω γ b →
    AuxNs427 Φ ω γ (a + b) ∧ AuxNs427 Φ ω γ (-a)) ∧
  ∀ γ γ' (a b : WittVector p (AuxStruct4 S fun _ : κ => m + 1)), AuxNs427 Φ ω γ a → AuxNs427 Φ ω γ' b →
    AuxNs427 Φ ω (γ + γ') (a * b)

variable {Φ : ℤ → Submodule K S} {ω : (aux_sym_384 fun _ : κ => m + 1) → ℤ} {γ γ' : ℤ}
  {a : WittVector p (AuxStruct4 S fun _ : κ => m + 1)}

private lemma aux_lem_15746 (γ : ℤ) : AuxNs427 (p := p) Φ ω γ 0 := fun j _ I => by
  simp [WittVector.zero_coeff]

omit [Fact p.Prime] in
private lemma AuxNs427.mono (hΦ : Monotone Φ) (ha : AuxNs427 Φ ω γ a) (h : γ' ≤ γ) :
    AuxNs427 Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (ha j hj I)

omit [Fact p.Prime] in
private lemma AuxNs427.congr (ha : AuxNs427 Φ ω γ a) (h : γ = γ') : AuxNs427 Φ ω γ' a := h ▸ ha

private lemma AuxNs427.pow (hC : aux_sym_223 (p := p) Φ ω)
    (h1 : AuxNs427 Φ ω 0 (1 : WittVector p (AuxStruct4 S fun _ : κ => m + 1))) (ha : AuxNs427 Φ ω γ a) :
    ∀ i : ℕ, AuxNs427 Φ ω ((i : ℤ) * γ) (a ^ i)
  | 0 => by
    rw [pow_zero]
    exact h1.congr (by simp)
  | i + 1 => by
    rw [pow_succ]
    exact (hC.2 _ _ _ _ (AuxNs427.pow hC h1 ha i) ha).congr (by push_cast; ring)

omit [Fact p.Prime] in
private lemma coeff_lem_88 {o : κ} {j : ℕ} (hj : j < m + 1) :
    (aux_sym_3790 p (fun _ : κ => m + 1) S o).coeff j = X (⟨(o, j), hj⟩ : aux_sym_384 fun _ : κ => m + 1) := by
  simp only [aux_sym_3790, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private lemma aux_lem_22968 (aux_sym_3753 : (1 : S) ∈ Φ 0) (hω : ∀ v, ω v = p ^ v.1.2 * (γ - 2 * v.1.2))
    (o : κ) : AuxNs427 Φ ω γ (aux_sym_3790 p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [coeff_lem_88 hj']
  erw [MvPolynomial.coeff_X]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : aux_sym_384 fun _ : κ => m + 1, Finsupp.weight ω (Finsupp.single v 1) = ω v := by
      intro v
      simp [Finsupp.weight_apply]
    erw [hw, hω]
    simpa using aux_sym_3753
  · exact zero_mem _

private lemma witt_ring_hom_lem_4 {s : WittVector p S}
    (hs : ∀ j ≤ m, s.coeff j ∈ Φ (-(p ^ j * (γ - 2 * j)))) :
    AuxNs427 Φ ω γ (WittVector.map (C : S →+* AuxStruct4 S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs with hI
  · subst hI
    simpa using hs j hj
  · exact zero_mem _

end Graded

section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private lemma finsupp_lem_67 {κ : Type} {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (I : aux_sym_87 fun _ : κ => m + 1) :
    ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight
      (fun v : aux_sym_384 (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have aux_sym_6589 : v.1.2 < m + 1 := v.2
  rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast
  ring

private lemma le_of_submodule_lem_38 {K S : Type} [Field K] [CommRing S] [Algebra K S] {a : ℤ}
    {X : Submodule K S} {y : S} (h : y ∈ (if a < 0 then ⊥ else X)) (hy : y ≠ 0) :
    0 ≤ a ∧ y ∈ X := by
  split_ifs at h with ha
  · exact absurd ((Submodule.mem_bot K).1 h) hy
  · exact ⟨by omega, h⟩

private def idealPrimeFinsetDef (p : ℕ) [Fact p.Prime] (m Γ n : ℕ) (κ S : Type) [CommRing S] :
    Ideal (AuxStruct4 S fun _ : κ => m + 1) where
  carrier := {P | ∀ a ∈ P.support, n ≤ index p m Γ a}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans (by unfold index; rw [map_add]; exact Nat.le_add_left _ _)

end Weights

section Reduction
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

private def aux_sym_27 (m : ℕ) (I₀ : Ideal A) :
    WittVector p A →+* TruncatedWittVector p (m + 1) (A ⧸ I₀) :=
  (WittVector.truncate (m + 1)).comp (WittVector.map (Ideal.Quotient.mk I₀))

private lemma aux_iff_lem_1135 (m : ℕ) (I₀ : Ideal A) {a b : WittVector p A} :
    aux_sym_27 m I₀ a = aux_sym_27 m I₀ b ↔ ∀ j < m + 1, a.coeff j - b.coeff j ∈ I₀ := by
  constructor
  · intro h j hj
    have := congrArg (fun y => y.coeff ⟨j, hj⟩) h
    simp only [aux_sym_27, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff] at this
    exact Ideal.Quotient.eq.1 this
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    simp only [aux_sym_27, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff]
    exact Ideal.Quotient.eq.2 (h i i.2)

private lemma finset_sum_mem_of_witt_lem {B : Type} [CommRing B] (f : WittVector p A →+* B)
    (h : WittVector p A) (e : ℤ) (n : ℕ) :
    f (wittFinsetSumDef_2 p h e n) =
      (1 + f h) ^ e.toNat * (∑ i ∈ Finset.range n, (-f h) ^ i) ^ (-e).toNat := by
  simp [wittFinsetSumDef_2, map_mul, map_pow, map_add, map_one, map_sum, map_neg]

private lemma of_witt_lem_4 (h : WittVector p A) (e : ℤ) (n : ℕ) :
    wittFinsetSumDef_2 p h e n * wittFinsetSumDef_2 p h (-e) n =
      (1 - (-h) ^ n) ^ (e.toNat + (-e).toNat) := by
  have hg : (1 + h) * ∑ i ∈ Finset.range n, (-h) ^ i = 1 - (-h) ^ n := by
    rw [← mul_neg_geom_sum, sub_neg_eq_add]
  rw [wittFinsetSumDef_2, wittFinsetSumDef_2, neg_neg, ← hg]
  generalize ∑ i ∈ Finset.range n, (-h) ^ i = g
  rw [mul_pow, pow_add, pow_add]
  ring

end Reduction

section Evaluation
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι κ : Type} [Field K] [CommRing S] [Algebra K S]

private lemma aux_mem_lem_2156 (I₀ : Ideal (AuxStruct4 S fun _ : κ => m + 1))
    (z z' : aux_sym_3628 p ι (AuxStruct4 S fun _ : κ => m + 1)) (Q : AuxNs536 K (m + 1) ι)
    (h : ∀ l, aux_sym_27 m I₀ (z l) = aux_sym_27 m I₀ (z' l)) : ev K _ z Q - ev K _ z' Q ∈ I₀ := by
  rw [← Ideal.Quotient.eq]
  have key : ∀ y : aux_sym_3628 p ι (AuxStruct4 S fun _ : κ => m + 1), Ideal.Quotient.mk I₀ (ev K _ y Q) =
      aeval (fun v : aux_sym_384 (fun _ : ι => m + 1) =>
        Ideal.Quotient.mkₐ K I₀ ((y v.1.1).coeff v.1.2)) Q := by
    intro y
    rw [← Ideal.Quotient.mkₐ_eq_mk K]
    exact MvPolynomial.comp_aeval_apply (R := K)
      (f := fun v : aux_sym_384 (fun _ : ι => m + 1) => (y v.1.1).coeff v.1.2) (Ideal.Quotient.mkₐ K I₀) Q
  rw [key, key]
  refine congrArg (fun f => aeval f Q) (funext fun v => ?_)
  rw [Ideal.Quotient.mkₐ_eq_mk]
  exact Ideal.Quotient.eq.2 ((aux_iff_lem_1135 m I₀).1 (h v.1.1) v.1.2 v.2)

private lemma aux_eq_lem_16167 (φ : (AuxStruct4 S fun _ : κ => m + 1) →ₐ[S] AuxStruct4 S fun _ : κ => m + 1)
    (z : aux_sym_3628 p ι (AuxStruct4 S fun _ : κ => m + 1)) (Q : AuxNs536 K (m + 1) ι) :
    φ (ev K _ z Q) = ev K _ (fun l => WittVector.map φ.toRingHom (z l)) Q := by
  change (φ.restrictScalars K) (aeval (fun v : aux_sym_384 (fun _ : ι => m + 1) =>
      (z v.1.1).coeff v.1.2) Q) = aeval (fun v : aux_sym_384 (fun _ : ι => m + 1) =>
      (WittVector.map φ.toRingHom (z v.1.1)).coeff v.1.2) Q
  rw [MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f Q) (funext fun v => ?_)
  rw [WittVector.map_coeff]
  rfl

end Evaluation

theorem aux_lem_10169 : auxDef_13250 := by
  intro hSub p _ m Γ δ n K S ι _ _ _ _ _ _ Q e x u₁ I hΓ hI
  classical
  have hn : 1 ≤ n := by omega
  let Y := aux_sym_3790 p (fun _ : Option ι => m + 1) S
  let h : WittVector p (AuxStruct4 S fun _ : Option ι => m + 1) :=
    (δ : WittVector p _) * WittVector.map C u₁ * Y none
  let η := aux_sym_2457 p m u₁ e δ n
  let φ : (AuxStruct4 S fun _ : Option ι => m + 1) →ₐ[S] AuxStruct4 S fun _ : Option ι => m + 1 :=
    aeval fun v => (η v.1.1).coeff v.1.2
  let A' : aux_sym_3628 p ι (AuxStruct4 S fun _ : Option ι => m + 1) := fun l =>
    WittVector.map C (x l) * (1 + Y (some l) + (e l : WittVector p _) * h)
  have hA : ∀ l, WittVector.map C (x l) + ∑ o, WittVector.map C (wittMatrixOptionDef p x u₁ e δ l o) *
      aux_sym_3790 p (fun _ : Option ι => m + 1) S o = A' l := by
    intro l
    rw [Fintype.sum_option]
    have hs : ∀ l' : ι, WittVector.map (C : S →+* AuxStruct4 S fun _ : Option ι => m + 1)
        (wittMatrixOptionDef p x u₁ e δ l (some l')) * Y (some l') =
        if l = l' then WittVector.map C (x l) * Y (some l) else 0 := by
      intro l'
      by_cases hl : l = l'
      · subst hl
        simp [wittMatrixOptionDef]
      · simp [wittMatrixOptionDef, hl]
    simp only [Y] at hs
    rw [Finset.sum_congr rfl fun l' _ => hs l', Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    simp only [A', h, Y, wittMatrixOptionDef, Option.elim, map_mul, map_natCast, map_intCast]
    ring
  have aux_sym_8854 : aux_sym_6637 p m x (wittMatrixOptionDef p x u₁ e δ) Q = ev K _ A' Q :=
    congrArg (fun z : aux_sym_3628 p ι (AuxStruct4 S fun _ : Option ι => m + 1) => ev K _ z Q) (funext hA)
  have h1 : ∑ J ∈ (wittOptionDef_2 p m Q x u₁ e δ n).support,
      (wittOptionDef_2 p m Q x u₁ e δ n).coeff J *
        (ev K _ (aux_sym_2457 p m u₁ e δ n) (monomial J 1)).coeff I =
      (φ (wittOptionDef_2 p m Q x u₁ e δ n)).coeff I := by
    conv_rhs => rw [(wittOptionDef_2 p m Q x u₁ e δ n).as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [φ, η, ev, aeval_monomial, map_one, one_mul, MvPolynomial.algebraMap_eq, coeff_C_mul]
  have h2 : φ (wittOptionDef_2 p m Q x u₁ e δ n) = ev K _ (fun l =>
      WittVector.map φ.toRingHom (wittOptionDef_3 p m x u₁ e δ n l)) Q := aux_eq_lem_16167 φ _ Q
  rw [h1, aux_sym_8854, h2]
  let h_step_49753 := idealPrimeFinsetDef p m Γ n (Option ι) S
  let ψ := aux_sym_27 (p := p) m h_step_49753
  let ψ' := ψ.comp (WittVector.map φ.toRingHom)
  have h_step_50932 : ∀ s : WittVector p S, WittVector.map φ.toRingHom (WittVector.map C s) =
      WittVector.map C s := by
    intro s
    ext j
    simp [WittVector.map_coeff, φ]
  have h_step_47749 : ∀ o, ψ' (Y o) = ψ (η o) := by
    intro o
    refine (aux_iff_lem_1135 m h_step_49753).2 fun j hj => ?_
    rw [WittVector.map_coeff, coeff_lem_88 hj]
    simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    erw [aeval_X]
    rw [sub_self]
    exact zero_mem _
  have hh : ψ' h = ψ h := by
    have e1 : ψ' h = ψ (δ : WittVector p _) * ψ (WittVector.map C u₁) * ψ' (Y none) := by
      simp only [ψ', h, RingHom.comp_apply, map_mul, map_natCast, h_step_50932]
    rw [e1, h_step_47749]
    simp only [h, map_mul]
    rfl
  let M' : aux_sym_3628 p ι (AuxStruct4 S fun _ : Option ι => m + 1) := fun l =>
    WittVector.map C (x l) * wittFinsetSumDef_2 p h (e l) n * (1 + η (some l))
  have hP : ∀ l, ψ' (wittOptionDef_3 p m x u₁ e δ n l) = ψ (M' l) := by
    intro l
    have hx : ψ' (WittVector.map C (x l)) = ψ (WittVector.map C (x l)) := by
      simp only [ψ', RingHom.comp_apply, h_step_50932]
    change ψ' (WittVector.map C (x l) * wittFinsetSumDef_2 p h (e l) n * (1 + Y (some l))) = _
    rw [map_mul, map_mul, map_add, map_one, hx, finset_sum_mem_of_witt_lem, hh, h_step_47749]
    simp only [M', h, map_mul, map_add, map_one, finset_sum_mem_of_witt_lem, map_natCast]
  have hη : ∀ l, 1 + η (some l) =
      (1 + Y (some l) + (e l : WittVector p _) * h) * wittFinsetSumDef_2 p h (-e l) n := by
    intro l
    change 1 + ((1 + Y (some l) + (e l : WittVector p _) * h) * wittFinsetSumDef_2 p h (-e l) n - 1) = _
    ring
  let c : ι → WittVector p (AuxStruct4 S fun _ : Option ι => m + 1) := fun l =>
    (∑ i ∈ Finset.range ((e l).toNat + (-e l).toNat), (1 - (-h) ^ n) ^ i) * (-(-1) ^ n)
  have hM : ∀ l, M' l = A' l + A' l * (h ^ n * c l) := by
    intro l
    have aux_sym_8200 := of_witt_lem_4 h (e l) n
    have h_step_54523 := geom_sum_mul (1 - (-h) ^ n) ((e l).toNat + (-e l).toNat)
    have hneg : (-h) ^ n = (-1) ^ n * h ^ n := neg_pow h n
    simp only [M', A', c]
    rw [hη]
    have hB : ∃ B, B = WittVector.map C (x l) * (1 + Y (some l) +
        ((e l : ℤ) : WittVector p (AuxStruct4 S fun _ : Option ι => m + 1)) * h) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ := hB
    rw [← hB]
    have hB' : WittVector.map C (x l) * wittFinsetSumDef_2 p h (e l) n * ((1 + Y (some l) +
        ((e l : ℤ) : WittVector p (AuxStruct4 S fun _ : Option ι => m + 1)) * h) *
          wittFinsetSumDef_2 p h (-e l) n) =
              B * (wittFinsetSumDef_2 p h (e l) n * wittFinsetSumDef_2 p h (-e l) n) := by
      rw [hB]; ring
    rw [hB']
    linear_combination B * aux_sym_8200 - B * h_step_54523 -
      B * (∑ i ∈ Finset.range ((e l).toNat + (-e l).toNat), (1 - (-h) ^ n) ^ i) * hneg
  let Φ₁ : ℤ → Submodule K S := fun a => if a < 0 then ⊥ else ⊤
  have hΦ₁ : Monotone Φ₁ := by
    intro a b hab
    simp only [Φ₁]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; omega)
  have h_step_7027 : (1 : S) ∈ Φ₁ 0 := by simp [Φ₁]
  have h_step_21840 : ∀ a b, Φ₁ a * Φ₁ b ≤ Φ₁ (a + b) := by
    intro a b
    simp only [Φ₁]
    split_ifs <;> first | (exfalso; omega) | simp
  let ω : (aux_sym_384 fun _ : Option ι => m + 1) → ℤ := fun v => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)
  obtain ⟨h_step_3641, h_step_52189, -⟩ := hSub p m K S (Option ι) Φ₁ ω hΦ₁ h_step_7027 h_step_21840
  have hC₁ : aux_sym_223 (p := p) Φ₁ ω := ⟨h_step_3641, h_step_52189⟩
  have hconst : ∀ s : WittVector p S, AuxNs427 Φ₁ ω 0 (WittVector.map C s) := fun s =>
    witt_ring_hom_lem_4 fun j _ => by
      have h1 := pow_nonneg (Int.natCast_nonneg p) j
      have h2 := Int.natCast_nonneg j
      have hnn : ¬ (-((p : ℤ) ^ j * (0 - 2 * j)) < 0) := by nlinarith
      simp only [Φ₁, hnn, ↓reduceIte]
      exact Submodule.mem_top
  have aux_sym_3753 : AuxNs427 Φ₁ ω 0 (1 : WittVector p (AuxStruct4 S fun _ : Option ι => m + 1)) := by
    have := hconst 1
    rwa [map_one] at this
  let aux_sym_7579 : Subring (WittVector p (AuxStruct4 S fun _ : Option ι => m + 1)) :=
    { carrier := {a | AuxNs427 Φ₁ ω 0 a}
      zero_mem' := aux_lem_15746 0
      one_mem' := aux_sym_3753
      add_mem' := fun ha hb => (hC₁.1 0 _ _ ha hb).1
      neg_mem' := fun ha => (hC₁.1 0 _ _ ha ha).2
      mul_mem' := fun ha hb => (hC₁.2 0 0 _ _ ha hb).congr (add_zero 0) }
  have h_step_44099 : (0 : ℤ) ≤ Γ := Int.natCast_nonneg Γ
  have h_step_21448 : ∀ o, AuxNs427 Φ₁ ω Γ (Y o) := fun o => aux_lem_22968 h_step_7027 (fun _ => rfl) o
  have h_step_33655 : ∀ o, Y o ∈ aux_sym_7579 := fun o => (h_step_21448 o).mono hΦ₁ h_step_44099
  have aux_sym_6035 : (δ : WittVector p (AuxStruct4 S fun _ : Option ι => m + 1)) ∈ aux_sym_7579 := by
    have := hconst (δ : WittVector p S)
    rwa [map_natCast] at this
  have h_step_42019 : AuxNs427 Φ₁ ω Γ h :=
    (hC₁.2 _ _ _ _ (hC₁.2 _ _ _ _ aux_sym_6035 (hconst u₁)) (h_step_21448 none)).congr (by ring)
  have aux_sym_8602 : h ∈ aux_sym_7579 := h_step_42019.mono hΦ₁ h_step_44099
  have h_step_37854 : ∀ l, A' l ∈ aux_sym_7579 := by
    intro l
    have he : ((e l : ℤ) : WittVector p (AuxStruct4 S fun _ : Option ι => m + 1)) ∈ aux_sym_7579 := by
      have := hconst ((e l : ℤ) : WittVector p S)
      rwa [map_intCast] at this
    exact aux_sym_7579.mul_mem (hconst _) (aux_sym_7579.add_mem (aux_sym_7579.add_mem aux_sym_7579.one_mem (h_step_33655 _)) (aux_sym_7579.mul_mem he aux_sym_8602))
  have hc0 : ∀ l, c l ∈ aux_sym_7579 := fun l =>
    aux_sym_7579.mul_mem (aux_sym_7579.sum_mem fun i _ => aux_sym_7579.pow_mem (aux_sym_7579.sub_mem aux_sym_7579.one_mem
      (aux_sym_7579.pow_mem (aux_sym_7579.neg_mem aux_sym_8602) n)) i) (aux_sym_7579.neg_mem (aux_sym_7579.pow_mem (aux_sym_7579.neg_mem aux_sym_7579.one_mem) n))
  have hE : ∀ l, ∀ j < m + 1, (A' l * (h ^ n * c l)).coeff j ∈ h_step_49753 := by
    intro l j hj a ha
    have hg : AuxNs427 Φ₁ ω (0 + ((n : ℤ) * Γ + 0)) (A' l * (h ^ n * c l)) :=
      hC₁.2 _ _ _ _ (h_step_37854 l) (hC₁.2 _ _ _ _ (AuxNs427.pow hC₁ aux_sym_3753 h_step_42019 n) (hc0 l))
    have hmem := hg j (by omega) a
    obtain ⟨hnn, -⟩ := le_of_submodule_lem_38 hmem (Finsupp.mem_support_iff.1 ha)
    have hidx := finsupp_lem_67 (p := p) (κ := Option ι) (by omega : 2 * m ≤ Γ) a
    have hpj : (1 : ℤ) ≤ (p : ℤ) ^ j :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    have hjm : (j : ℤ) ≤ m := by omega
    have h_step_34862 : (n : ℤ) * (2 * m + 2) ≤ n * Γ := by
      have := Nat.mul_le_mul_left n hΓ
      exact_mod_cast this
    have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
    have hmn : (m : ℤ) ≤ m * n := by nlinarith
    have hX : (n : ℤ) ≤ n * Γ - 2 * j := by linarith
    have h_step_55233 : (n : ℤ) * Γ - 2 * j ≤ (p : ℤ) ^ j * (n * Γ - 2 * j) := by
      nlinarith [mul_le_mul_of_nonneg_right hpj (by linarith : (0 : ℤ) ≤ n * Γ - 2 * j)]
    have hfin : (n : ℤ) ≤ index p m Γ a := by
      rw [hidx]
      have : Finsupp.weight ω a - (p : ℤ) ^ j * (0 + ((n : ℤ) * Γ + 0) - 2 * j) ≥ 0 := hnn
      simp only [zero_add, add_zero] at this
      linarith
    exact_mod_cast hfin
  have h_step_23599 : ∀ l, ψ (A' l) = ψ' (wittOptionDef_3 p m x u₁ e δ n l) := by
    intro l
    have h0 : ψ (A' l * (h ^ n * c l)) = ψ 0 :=
      (aux_iff_lem_1135 m h_step_49753).2 fun j hj => by simpa [WittVector.zero_coeff] using hE l j hj
    rw [hP, hM, map_add, h0, map_zero, add_zero]
  have hd := aux_mem_lem_2156 h_step_49753 A' (fun l => WittVector.map φ.toRingHom
    (wittOptionDef_3 p m x u₁ e δ n l)) Q h_step_23599
  by_contra aux_sym_8036
  have hs : I ∈ (ev K _ A' Q - ev K _ (fun l => WittVector.map φ.toRingHom
      (wittOptionDef_3 p m x u₁ e δ n l)) Q).support := by
    rw [MvPolynomial.mem_support_iff, coeff_sub]
    exact sub_ne_zero.2 aux_sym_8036
  have := hd I hs
  omega

end aux_sym_5167.AuxNs1036
