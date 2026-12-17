import Proofs.WittVector.WittMvpolySubmoduleEq40
import Proofs.WittVector.WittMvpolyMatrixEq25
import Proofs.WittVector.WittMvpolyRingHom34
import Proofs.WittVector.WittMvpolyMatrixEq17

section

noncomputable section

namespace aux_sym_4781.AuxNs2318

open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_4781.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

private theorem mem_of_prime_lem_15 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [Field K] {ω : ι → ℝ} {a : aux_sym_87 dep} {γ : ℝ} (h : aux_sym_377 p ω a ≤ γ) :
    (monomial a (1 : K) : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω γ :=
  aux_sym_6919.2 fun b hb => by rwa [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem aux_eq_lem_7671 {p : ℕ} {ι : Type} {dep : ι → ℕ} {ω ω' : ι → ℝ} {a : aux_sym_87 dep}
    (h : ∀ v ∈ a.support, ω v.1.1 = ω' v.1.1) : aux_sym_377 p ω a = aux_sym_377 p ω' a := by
  simp only [aux_sym_377, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v aux_sym_6589 => by rw [h v aux_sym_6589]

private def auxDef_8835 {r m : ℕ} (w : aux_sym_384 (auxDef_10575 r m)) :
    aux_sym_384 (fun _ : Fin 7 => m + 1) :=
  ⟨(if w.1.1 = aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 then 1 else 0, w.1.2), w.2⟩

private theorem aux_eq_lem_8845 (p : ℕ) {r m : ℕ} (A : aux_sym_87 (auxDef_10575 r m)) :
    aux_sym_377 p 1 (A.mapDomain auxDef_8835) = aux_sym_377 p 1 A := by
  simp only [aux_sym_377, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
  rfl

private def auxDef_9631 (p r m : ℕ) : aux_sym_87 (auxDef_10575 r m) :=
  ∑ v : Fin 3, ∑ j : Fin (r ^ 2 + 1),
    Finsupp.single (auxDef_9871 (aux_sym_5167.aux_sym_349.AuxStruct24.u v j)) ((ex r j - 1) * p ^ m)

private theorem of_prime_lem_120 (p : ℕ) [Fact p.Prime] (r m : ℕ) :
    aux_sym_2528 p (auxDef_10575 r m) (aux_sym_7932 p) (map (Int.castRingHom _) (aux_sym_5167.aux_sym_349.aux_sym_5421 r)) =
      monomial (auxDef_9631 p r m) 1 := by
  simp only [auxDef_9631, monomial_sum_one, ← X_pow_eq_monomial, aux_sym_5167.aux_sym_349.aux_sym_5421, map_prod, map_pow,
      map_X]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [aux_sym_2528, aeval_X, aux_sym_3790, WittVector.coeff_mk, auxDef_10575, Nat.add_sub_cancel,
    Nat.zero_lt_succ, ↓reduceDIte]
  rw [← pow_mul, mul_comm]
  rfl

private theorem aux_le_lem_4664 (p r m G : ℕ) {R : aux_sym_87 (auxDef_10575 r m)}
    (hR : ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ ex r j →
      (ex r j - 1) * G * p ^ m ≤ R (auxDef_9871 (aux_sym_5167.aux_sym_349.AuxStruct24.u v j))) :
    G • auxDef_9631 p r m ≤ R := by
  intro w
  simp only [Finsupp.smul_apply, smul_eq_mul, auxDef_9631, Finsupp.finsetSum_apply]
  by_cases hw : ∃ v j, auxDef_9871 (aux_sym_5167.aux_sym_349.AuxStruct24.u v j) = w
  · obtain ⟨v, j, rfl⟩ := hw
    have hinj : ∀ v' j', auxDef_9871 (m := m) (aux_sym_5167.aux_sym_349.AuxStruct24.u v' j') = auxDef_9871
        (aux_sym_5167.aux_sym_349.AuxStruct24.u v j) ↔
        v' = v ∧ j' = j := by
      refine fun v' j' => ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
      simpa [auxDef_9871] using congrArg (fun w : aux_sym_384 (auxDef_10575 r m) => w.1.1) h
    simp only [Finsupp.single_apply, hinj]
    rw [Fintype.sum_eq_single v fun v' aux_sym_6589 => by simp [aux_sym_6589],
      Fintype.sum_eq_single j fun j' hj => by simp [hj]]
    simp only [and_self, ↓reduceIte]
    rcases lt_or_ge (ex r j) 2 with he | he
    · simp [show ex r j - 1 = 0 by omega]
    · exact (le_of_eq (by ring)).trans (hR v j he)
  · simp only [not_exists] at hw
    simp [hw]

private theorem eq_of_prime_finset_lem_5 (p : ℕ) [Fact p.Prime] (r m : ℕ)
    (b : aux_sym_87 (auxDef_10575 r m))
    (hb : ∀ w ∈ b.support, w.1.1 ∉ ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389} : Finset
        (aux_sym_5167.aux_sym_349.AuxStruct24 r))) :
    algHomAevalDef_3 p (aux_sym_7932 p) r m (monomial b 1) = monomial b 1 := by
  rw [aeval_unique (algHomAevalDef_3 p (aux_sym_7932 p) r m), aeval_monomial, monomial_eq, map_one, C_1,
    one_mul, one_mul]
  refine Finsupp.prod_congr fun w hw => ?_
  have hy := hb _ hw
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  exact congrArg (· ^ b w) (eq_of_prime_lem_55 p r m w.1.1 w.1.2 w.2 hy.1 hy.2)

private theorem eq_of_prime_finset_lem_2 (p : ℕ) [Fact p.Prime] (r m : ℕ)
    (A : aux_sym_87 (auxDef_10575 r m))
    (hA : ∀ w ∈ A.support, w.1.1 ∈ ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389} : Finset
        (aux_sym_5167.aux_sym_349.AuxStruct24 r))) :
    ev (aux_sym_7932 p) (fun _ : Fin 7 => m + 1) (aevalDef_23 p (aux_sym_7932 p) r m)
      (monomial (A.mapDomain auxDef_8835) 1) = algHomAevalDef_3 p (aux_sym_7932 p) r m (monomial A 1) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
    fun _ _ _ => pow_add _ _ _, aeval_unique (algHomAevalDef_3 p (aux_sym_7932 p) r m), aeval_monomial, map_one,
    one_mul]
  refine Finsupp.prod_congr fun w hw => ?_
  obtain ⟨⟨y, j⟩, hj⟩ := w
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA _ hw with rfl | rfl
  · exact congrArg (· ^ A _) (coeff_eq_of_prime_lem_4 p r m j hj).symm
  · exact congrArg (· ^ A _) (coeff_eq_of_prime_lem_2 p r m j hj).symm

private theorem submodule_mem_of_prime_lem_3 (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hk : auxDef_6229 r s l m ≤ k) (a : aux_sym_87 (auxDef_10575 r m))
    (h₁ : aux_sym_377 p 1 a ≤ ((r : ℝ) + 1 + 6 * r ^ 4) * ((2 * aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s) : ℕ) : ℝ))
    (h₂ : aux_sym_377 p (aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389}) a ≤ ((2 * aux_sym_5167.aux_sym_349.aux_sym_4230 m *
        (l + s) : ℕ) : ℝ))
    (ha : AuxNs1998 p r s l m a) :
    algHomAevalDef_3 p (aux_sym_7932 p) r m (monomial a 1) ∈
      (Submodule.span (aux_sym_7932 p) {auxDef_6301 p _ r m aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_18 ^ (aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l
          - (2 * s + 1)))} ⊔
        submoduleDef_66 p (aux_sym_7932 p) r m k) *
          submoduleDef_45 p (auxDef_10575 r m) _ 1 (auxDef_6229 r s l m) := by
  classical
  set D : ℝ := ((2 * aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s) : ℕ) : ℝ) with hD
  set G := aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l - (2 * s + 1))
  set A := a.filter
      fun w => w.1.1 ∈ ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389} : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r))
  set R := a.filter
      fun w => w.1.1 ∉ ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389} : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r))
  have hAs : ∀ w ∈ A.support, w.1.1 ∈ ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389} : Finset
      (aux_sym_5167.aux_sym_349.AuxStruct24 r)) := fun w hw =>
    by_contra fun h => Finsupp.mem_support_iff.1 hw (Finsupp.filter_apply_neg _ _ h)
  have hRs : ∀ w ∈ R.support, w.1.1 ∉ ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389} : Finset
      (aux_sym_5167.aux_sym_349.AuxStruct24 r)) := fun w hw h =>
    Finsupp.mem_support_iff.1 hw (Finsupp.filter_apply_neg _ _ (not_not.2 h))
  have h_step_10155 : A + R = a := Finsupp.filter_add_filter_not a _
  have aux_sym_3753 : ∀ y : aux_sym_5167.aux_sym_349.AuxStruct24 r, (0 : ℝ) ≤ (1 : aux_sym_5167.aux_sym_349.AuxStruct24 r → ℝ) y := fun _ => zero_le_one
  have hAa : aux_sym_377 p (aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389}) a = aux_sym_377 p 1 A := by
    have h_step_12408 : aux_sym_377 p (aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389}) R = 0 := by
      rw [aux_eq_lem_7671 (ω' := 0) fun w hw => by simp [aux_sym_5845, hRs w hw]]
      simp [aux_sym_377, Finsupp.weight_apply, Finsupp.sum]
    rw [← h_step_10155, aux_lem_25787, h_step_12408, add_zero, aux_eq_lem_7671 (ω' := 1) fun w hw => by simp [aux_sym_5845, hAs w hw]]
  have hAD : aux_sym_377 p 1 A ≤ D := hAa ▸ h₂
  have aux_sym_8921 : aux_sym_377 p 1 A + aux_sym_377 p 1 R ≤ ((r : ℝ) + 1 + 6 * r ^ 4) * D := by rwa [← aux_lem_25787, h_step_10155]
  have h_step_37854 := aux_le_lem_931 (p := p) aux_sym_3753 A
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have h_step_45546 : (r : ℝ) + 2 ≤ 6 * r ^ 4 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [pow_le_pow_left₀ zero_le_two this 3]
  have h_step_19852 : (auxDef_6229 r s l m : ℝ) = 18 * r ^ 4 * D := by
    rw [hD, auxDef_6229]; push_cast; ring
  have h_step_3248 : 18 * (r : ℝ) ^ 4 * D ≤ k := h_step_19852 ▸ (by exact_mod_cast hk)
  have h_step_41247 : D ≤ 18 * (r : ℝ) ^ 4 * D := by nlinarith
  have hsplit : algHomAevalDef_3 p (aux_sym_7932 p) r m (monomial a 1) =
      algHomAevalDef_3 p (aux_sym_7932 p) r m (monomial A 1) * monomial R 1 := by
    rw [← h_step_10155, ← eq_of_prime_finset_lem_5 p r m R hRs, ← map_mul, monomial_mul_monomial,
      one_mul]
  have h_step_29732 : algHomAevalDef_3 p (aux_sym_7932 p) r m (monomial A 1) ∈
      submoduleDef_45 p (auxDef_10575 r m) (aux_sym_7932 p) 1 (6 * r ^ 4 * aux_sym_377 p 1 A) :=
    mem_of_prime_lem_36 p r m hr _ _ (mem_of_prime_lem_15 le_rfl)
  rcases ha with hz | hz
  ·
    have hI : algHomAevalDef_3 p (aux_sym_7932 p) r m (monomial A 1) ∈ submoduleDef_66 p (aux_sym_7932 p) r m k := by
      rw [← eq_of_prime_finset_lem_2 p r m A hAs, submoduleDef_66, aux_sym_5167.aux_sym_8787]
      refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨aux_iff_lem_1923.2 fun b hb => ?_,
        mem_of_prime_lem_15 ?_⟩)
      · rw [Finset.mem_singleton.1 (support_monomial_subset hb), aux_eq_lem_8845,
          ← hAa]
        exact hz
      · rw [aux_eq_lem_8845]
        linarith
    rw [hsplit]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right hI) (mem_of_prime_lem_15 ?_)
    rw [h_step_19852]
    nlinarith [mul_nonneg (sub_nonneg.2 h_step_45546) hD0]
  ·
    set E := auxDef_9631 p r m
    set ψ := auxDef_6301 p (aux_sym_7932 p) r m aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_18
    have hle : G • E ≤ R := aux_le_lem_4664 p r m G fun v j he =>
      (hz v j he).trans_eq (Finsupp.filter_apply_pos _ _ (by simp [auxDef_9871])).symm
    set R' := R - G • E
    have hR' : G • E + R' = R := add_tsub_cancel_of_le hle
    have h_step_4308 := aux_le_lem_931 (p := p) aux_sym_3753 E
    have h_step_27039 : (G : ℝ) * aux_sym_377 p 1 E + aux_sym_377 p 1 R' = aux_sym_377 p 1 R := by
      rw [← hR', aux_lem_25787]
      simp only [aux_sym_377, map_nsmul, nsmul_eq_mul]
    have aux_sym_6640 : 1 ≤ k := by
      refine le_trans (Nat.pos_of_ne_zero ?_) hk
      unfold auxDef_6229 aux_sym_5167.aux_sym_349.aux_sym_4230
      have : 0 < l + s := by omega
      positivity
    have hrel : ψ - monomial E 1 ∈ submoduleDef_66 p (aux_sym_7932 p) r m k := by
      have := mem_of_prime_lem_2 p r m k 6 aux_sym_6640
      rw [show aux_sym_5167.aux_sym_349.rel r 6 = X aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_18 - aux_sym_5167.aux_sym_349.aux_sym_5421 r from rfl, map_sub,
          map_X, map_sub, of_prime_lem_120] at this
      exact this
    have hψ : ψ ∈ submoduleDef_45 p (auxDef_10575 r m) (aux_sym_7932 p) 1 1 := by
      simpa [ψ, auxDef_6301] using mem_of_mvpoly_lem_95 (p := p) (dep := auxDef_10575 r m)
        (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X (aux_sym_7932 p) (aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_18 : aux_sym_5167.aux_sym_349.AuxStruct24 r))
    have h_step_21346 : (monomial R (1 : aux_sym_7932 p)) = monomial E 1 ^ G * monomial R' 1 := by
      rw [monomial_pow, one_pow, monomial_mul_monomial, one_mul, hR']
    set S := ∑ i ∈ Finset.range G, ψ ^ i * monomial E 1 ^ (G - 1 - i)
    have h_step_54523 : S * (ψ - monomial E 1) = ψ ^ G - monomial E 1 ^ G := geom_sum₂_mul _ _ _
    have hS : S ∈ submoduleDef_45 p (auxDef_10575 r m) (aux_sym_7932 p) 1 (G + G * aux_sym_377 p 1 E) := by
      refine Submodule.sum_mem _ fun i hi => aux_sym_3449
        (aux_sym_3570 (aux_mem_lem_1507 hψ i) (aux_mem_lem_1507 (mem_of_prime_lem_15 le_rfl) _)) ?_
      have h₁ : (i : ℝ) ≤ G := by exact_mod_cast (Finset.mem_range.1 hi).le
      have h₂ : ((G - 1 - i : ℕ) : ℝ) ≤ G := by exact_mod_cast by omega
      nlinarith
    set c := algHomAevalDef_3 p (aux_sym_7932 p) r m (monomial A 1) * monomial R' 1
    have hc : c ∈ submoduleDef_45 p (auxDef_10575 r m) (aux_sym_7932 p) 1 (6 * r ^ 4 * aux_sym_377 p 1 A + aux_sym_377 p 1 R') :=
      aux_sym_3570 h_step_29732 (mem_of_prime_lem_15 le_rfl)
    have h_step_21301 : (G : ℝ) ≤ D := by
      rw [hD]
      exact_mod_cast (Nat.mul_le_mul_left (aux_sym_5167.aux_sym_349.aux_sym_4230 m)
          (by omega : l - (2 * s + 1) ≤ 2 * (l + s))).trans
        (by ring_nf; rfl)
    have heq : algHomAevalDef_3 p (aux_sym_7932 p) r m (monomial a 1) =
        ψ ^ G * c - (ψ - monomial E 1) * (S * c) := by
      rw [hsplit, h_step_21346]
      linear_combination c * h_step_54523
    rw [heq, h_step_19852]
    have h_step_55556 := mul_nonneg (sub_nonneg.2 hAD) (by linarith : (0 : ℝ) ≤ 6 * r ^ 4 - 1)
    have h_step_16192 := mul_nonneg (sub_nonneg.2 h_step_45546) hD0
    have hGE := mul_nonneg (Nat.cast_nonneg G) h_step_4308
    refine Submodule.sub_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _)) (aux_sym_3449 hc ?_))
      (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) (aux_sym_3449 (aux_sym_3570 hS hc) ?_))
    · nlinarith
    · nlinarith

theorem submodule_mem_of_prime_lem (p : ℕ) [Fact p.Prime] (r s l m k : ℕ)
    (P : AuxStruct4 (aux_sym_7932 p) (auxDef_2553 2 (m + 1))) (aux_sym_3628 : AuxStruct4 (aux_sym_7932 p) (auxDef_10575 r m)) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : auxDef_6229 r s l m ≤ k)
    (hP : P ∈ aux_sym_5976 p (aux_sym_7932 p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s)
    (hE : ev (p := p) (aux_sym_7932 p) (auxDef_2553 2 (m + 1)) (auxDef_13196 p (aux_sym_7932 p) r m) P =
      (auxDef_6301 p _ r m aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 * auxDef_6301 p _ r m aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246) ^ auxDef_9942
          r s l m * aux_sym_3628) :
    aux_sym_3628 ∈ (Submodule.span (aux_sym_7932 p) {auxDef_6301 p _ r m aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_18 ^ (aux_sym_5167.aux_sym_349.aux_sym_4230 m *
        (l - (2 * s + 1)))} ⊔
        submoduleDef_66 p (aux_sym_7932 p) r m k) *
      submoduleDef_45 p (auxDef_10575 r m) _ 1 (auxDef_6229 r s l m) := by
  obtain ⟨h_step_37751, h_step_42058, h₁, h₂, h₃, h₄, h₅⟩ := mem_of_prime_lem_68 p r s l m P hr hl hp hP
  obtain rfl := eq_of_prime_lem_77 p r m _ aux_sym_3628 h_step_37751 (hE.symm.trans h_step_42058)
  obtain ⟨hd, h_step_53036⟩ := mem_of_prime_lem_42 p r s l m aux_sym_3628 hr hl h₁ h₂ h₃ h₄ h₅
  obtain ⟨hs, hsab⟩ := mem_of_prime_lem_73 p r m hr _ _ aux_sym_3628 (Nat.cast_nonneg _) hd h_step_53036
  have aux_sym_5944 := mem_of_prime_lem_5 p r s l m P aux_sym_3628 hr hl hp hP hE
  rw [← eq_of_prime_lem_127 p r m aux_sym_3628, (aux_decl_629 p (aux_sym_7932 p) r m aux_sym_3628).as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [show ∀ c : aux_sym_7932 p, monomial a c = c • monomial a 1 from fun c => by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
  refine Submodule.smul_mem _ _ (submodule_mem_of_prime_lem_3 p r s l m k hr hl hk a ?_
    (aux_sym_6919.1 hsab a ha) (aux_sym_5944 a ha))
  have := aux_sym_6919.1 hs a ha
  push_cast at this ⊢
  linarith

end aux_sym_4781.AuxNs2318
