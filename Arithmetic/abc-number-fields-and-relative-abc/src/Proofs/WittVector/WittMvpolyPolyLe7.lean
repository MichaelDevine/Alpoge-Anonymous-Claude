import Proofs.WittVector.WittMvpolySubmodule103
import Proofs.WittVector.WittMvpolyPolyMono2

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V aux_sym_5167.aux_sym_10678.AuxNs243
open aux_sym_5167.V.aux_sym_309 (specialize AuxNs5676 aux_sym_311 auxDef_230 auxDef_8776)
open aux_sym_5167.V.aux_sym_309.AuxNs6365 (wittRingHomDef_4 coeff_eq_of_witt_lem_25 witt_alg_hom_of_mvpoly_lem_5 aux_eq_lem_2330 aux_sym_3449)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open Fintype (card)
open aux_sym_5167.aux_sym_10058

private lemma aux_le_lem_8312 {g n k c k' : ℕ} (hn : n ≤ g) (hk : k ≤ g) (hc : c ≤ g)
    (hk' : (g + 2) ^ 20 ≤ k') :
    g + n * k + (1 + c * g) ≤ (g + 2) ^ 3 ∧ 2 + n * k ≤ (g + 2) ^ 3 ∧
      2 * (g + 2) ^ 3 + 2 * (g + 2) ^ 8 ≤ (g + 2) ^ 12 ∧ (g + 2) ^ 3 ≤ k' ∧ n * k + 2 ≤ k' := by
  have hnk : n * k ≤ g * g := Nat.mul_le_mul hn hk
  have hcg : c * g ≤ g * g := Nat.mul_le_mul_right _ hc
  have h3 : (g + 2) ^ 3 = g * g * g + 6 * (g * g) + 12 * g + 8 := by ring
  have h_step_53984 : (g + 2) ^ 3 ≤ (g + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_17156 : 16 ≤ (g + 2) ^ 4 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) 4)
  have h_step_41701 : (g + 2) ^ 3 ≤ k' := le_trans (Nat.pow_le_pow_right (by omega) (by norm_num)) hk'
  refine ⟨by omega, by omega, ?_, h_step_41701, by omega⟩
  calc 2 * (g + 2) ^ 3 + 2 * (g + 2) ^ 8 ≤ 16 * (g + 2) ^ 8 := by omega
    _ ≤ (g + 2) ^ 4 * (g + 2) ^ 8 := Nat.mul_le_mul_right _ h_step_17156
    _ = (g + 2) ^ 12 := by ring

private lemma sum_eq_of_finset_prod_lem {φ S : Type} [Fintype φ] [DecidableEq φ] [CommRing S] {A : ℕ}
    {q d e M U mu cof x0 den h_step_22060 aux_sym_7206 aux_sym_4007 : S} {y g n0 n1 b v ρ π : φ → S}
    (hde : d * e = 1) (hvb : ∀ f, v f * b f = 1) (h_step_4186 : den * h_step_22060 = 1)
    (hq : ∀ f, q = e * b f * ρ f + π f)
    (aux_sym_8526 : den * ∏ f, b f =
      cof * x0 ^ A * M * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f')
    (hM : M * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f' =
      U * (∑ f, g f * n0 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f' +
        mu * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f'))
    (hP : aux_sym_7206 = M * ∑ f, y f * n1 f ^ A * ρ f)
    (hQ : aux_sym_4007 = ∑ f, g f * n0 f ^ A * ρ f + mu * ∑ f, y f * n1 f ^ A * ρ f) :
    q = aux_sym_7206 * (cof * x0 ^ A * h_step_22060) + ∑ f, π f * (cof * x0 ^ A * h_step_22060 * M * y f * n1 f ^ A * d * v f) ∧
      aux_sym_7206 - U * aux_sym_4007 =
        -∑ f, π f * (d * v f * (M * y f * n1 f ^ A - U * g f * n0 f ^ A - U * mu * y f * n1
            f ^ A)) := by
  have hρ : ∀ f, ρ f = d * v f * (q - π f) := fun f => by
    linear_combination (-(d * v f)) * hq f - ρ f * (v f * b f) * hde - ρ f * hvb f
  have hV : ∀ a : φ → S, (∑ f, a f * ∏ f' ∈ Finset.univ.erase f, b f') * ∏ f, v f = ∑ f,
      a f * v f := by
    intro a
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    have h1 : (∏ f' ∈ Finset.univ.erase f, b f') * ∏ f' ∈ Finset.univ.erase f, v f' = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun f' _ => by rw [mul_comm]; exact hvb f'
    rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ f)]
    linear_combination (a f * v f) * h1
  have h_step_36524 : (∏ f, b f) * ∏ f, v f = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun f _ => by rw [mul_comm]; exact hvb f
  have h2 := hV fun f => y f * n1 f ^ A * d
  have h3 := hV fun f => g f * n0 f ^ A * d
  simp only [mul_assoc] at h2 h3
  have hs : ∀ a : φ → S, ∑ f, a f * ρ f = q * ∑ f, a f * (d * v f) - ∑ f,
      π f * (a f * (d * v f)) := by
    intro a
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by rw [hρ f]; ring
  have hsy := hs fun f => y f * n1 f ^ A
  have hsg := hs fun f => g f * n0 f ^ A
  have h_step_13317 : ∑ f, π f * (cof * x0 ^ A * h_step_22060 * M * y f * n1 f ^ A * d * v f) =
      cof * x0 ^ A * h_step_22060 * M * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
  have h_step_44567 : ∑ f, π f * (d * v f * (M * y f * n1 f ^ A - U * g f * n0 f ^ A - U * mu * y f * n1
      f ^ A)) =
      M * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) - U * ∑ f, π f * (g f * n0 f ^ A * (d * v f)) -
        U * mu * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [h_step_13317, h_step_44567]
  simp only [mul_assoc] at hsy hsg aux_sym_8526 hM hP hQ h2 h3 ⊢
  constructor
  · linear_combination (-(cof * (x0 ^ A * h_step_22060))) * hP - cof * (x0 ^ A * (h_step_22060 * M)) * hsy +
      q * (cof * (x0 ^ A * (h_step_22060 * M))) * h2 + q * h_step_22060 * (∏ f, v f) * aux_sym_8526 -
      q * (∏ f, b f) * (∏ f, v f) * h_step_4186 - q * h_step_36524
  · linear_combination hP + M * hsy - U * hQ - U * hsg - U * mu * hsy +
      q * (-M * h2 + U * h3 + U * mu * h2 + (∏ f, v f) * hM)

section aux_sym_2770
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {η S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S] [CharP S p]
  (y : η → WittVector p S)

private lemma mem_of_witt_lem_16 (hn : 0 < n) {c : ℝ} {w : WittVector p S}
    (hw : aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y c w) :
    wittRingHomDef_4 p n S w ∈ aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y c := by
  have h := aux_sym_280.aux_lem_4412 p (aux_sym_7932 p) n y (hw 0 hn) (p ^ (n - 1))
  rw [coeff_eq_of_witt_lem_25]
  convert h using 2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [Nat.add_sub_cancel, zero_add, pow_one]
  push_cast
  field_simp
  ring

private lemma witt_alg_hom_mem_lem (w : WittVector p (aux_sym_7932 p)) :
    wittRingHomDef_4 p n S (WittVector.map (algebraMap (aux_sym_7932 p) S) w) ∈ aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y 0 := by
  rw [coeff_eq_of_witt_lem_25, WittVector.map_coeff, ← map_pow]
  exact aux_sym_280.alg_hom_mem_lem_21 p (aux_sym_7932 p) n y _

omit [Algebra (aux_sym_7932 p) S] in
private lemma eval_eq_of_witt_mvpoly_lem {γ σ : Type} (c : γ → WittVector p S) (z : σ → WittVector p S)
    (F : MvPolynomial (γ ⊕ σ) ℤ) :
    wittRingHomDef_4 p n S (aux_sym_636 c z F) = eval₂ (Int.castRingHom S)
        (fun a => wittRingHomDef_4 p n S (Sum.elim c z a)) F := by
  rw [aux_sym_636, ← RingHom.comp_apply, comp_eval₂Hom, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

omit [CharP S p] in
private lemma eval_mem_of_mvpoly_lem_5 {σ : Type} (v : σ → S) (aux_sym_6589 : ∀ a, v a ∈ aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y 1)
    (F : MvPolynomial σ ℤ) {g : ℕ} (hF : F.totalDegree ≤ g) :
    eval₂ (Int.castRingHom S) v F ∈ aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y g := by
  have h : eval₂ (Int.castRingHom S) v F = aeval v (map (Int.castRingHom (aux_sym_7932 p)) F) := by
    rw [aeval_def, eval₂_map]
    congr 1
    exact RingHom.ext_int _ _
  rw [h]
  refine aux_sym_280.aeval_mem_of_mvpoly_finsupp_lem p (aux_sym_7932 p) n y v (fun _ => 1) aux_sym_6589 _ fun d hd => ?_
  have aux_sym_8921 : d.degree ≤ g := (le_totalDegree (support_map_subset _ _ hd)).trans hF
  have hw : Finsupp.weight (fun _ : σ => (1 : ℝ)) d = (d.degree : ℝ) := by
    rw [Finsupp.degree_eq_weight_one]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hw]
  exact_mod_cast aux_sym_8921

omit [CharP S p] in
private lemma prod_mem_lem_14 {α : Type} (s : Finset α) (f : α → S) {c : ℝ}
    (h : ∀ a ∈ s, f a ∈ aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y c) :
    ∏ a ∈ s, f a ∈ aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_280.aux_mem_lem_2056 p (aux_sym_7932 p) n y
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    convert aux_sym_280.aux_mem_lem_1003 p (aux_sym_7932 p) n y (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)) using 2
    push_cast
    ring

end aux_sym_2770

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]

theorem submodule_option_mem_of_witt_lem (aux_sym_8661 : AuxNs272.wittPrimeCoeffDef_6) (𝒜 : AuxNs5089 γ ι ζ φ μ κ) (n k g : ℕ)
    (den cof : μ → _) (num : μ → _) (hn : 0 < n)
    (hP : ∀ j, AuxNs5676 (𝒜.AuxNs334 j) (n * k) 0 (den j) (cof j) (num j))
    (hg : n + k + card φ + card μ ≤ g)
    (hb : ∀ j, aux_sym_388 g (den j) ∧ aux_sym_388 g (cof j) ∧ ∀ l, aux_sym_388 g (num j l))
    (p : ℕ) [Fact p.Prime] (c' : Option γ → AuxNs265 p) (c : γ → AuxNs265 p)
    (hc : ∀ a, c' (some a) = c' none * c a)
    (τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × auxDef_230 ζ φ → ℝ) (s s' : μ → ℝ)
    (hτ : ∀ j, 0 ≤ s j ∧ ∀ f, τ (.inl (.inr (j, .inl (f, 1)))) ≤ s j ∧
      τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' j ∧ ∀ i, τ (.inr (j, some (f, true, i))) ≤ s j)
    (k' : ℕ) (hk' : (g + 2) ^ 20 ≤ k')
    (S : Type) [Field S] [Algebra (aux_sym_7932 p) S] [CharP S p]
    (x : aux_sym_3628 p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × auxDef_230 ζ φ) S) (E : WittVector p S)
    (hE : wittMvpolyRingHomDef p (aux_sym_7932 p) (x ∘ .inl) (specialize c' (∏ j, rename (aux_sym_268 j) (den j))) * E = 1)
    (hnum : ∀ l, x (.inr l) = E * wittMvpolyRingHomDef p (aux_sym_7932 p) (x ∘ .inl)
      (specialize c' (rename (aux_sym_268 l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1,
          rename (aux_sym_268 j) (den j))))
    (t : ι → WittVector p S) (aux_sym_9728 : WittVector p S)
    (hX : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l)
    (h_step_10826 : aux_sym_636 (fun a => WittVector.map (algebraMap (aux_sym_7932 p) S) (c a)) t 𝒜.D * aux_sym_9728 = 1)
    (hDs : aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
        o.elim E (x ∘ .inl)) (((g + 2) ^ 8 : ℕ) : ℝ)
      (aux_sym_636 (fun a => WittVector.map (algebraMap (aux_sym_7932 p) S) (c a)) t 𝒜.D))
    (h_step_248 : ∀ j f, ∃ v ∈ aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n (fun o :
        Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) => o.elim E (x ∘ .inl)) (((g + 2) ^ 8 : ℕ) : ℝ),
      v * (aux_sym_636 (fun a => WittVector.map (algebraMap (aux_sym_7932 p) S) (c a)) t (𝒜.β j f)).coeff
          0 ^ p ^ (n - 1) = 1)
    (j : μ) (q : S) (h_step_29978 : Submodule (aux_sym_7932 p) S)
    (hq : ∀ f, q ∈ Submodule.span (aux_sym_7932 p)
        {(aux_sym_9728 * aux_sym_636 (fun a => WittVector.map (algebraMap (aux_sym_7932 p) S) (c a)) t (𝒜.β j f)).coeff
            0 ^ p ^ (n - 1)} *
        aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n
          (fun i => aux_sym_9728 * aux_sym_636 (fun a => WittVector.map (algebraMap (aux_sym_7932 p) S) (c a)) t (𝒜.z j f i))
              k ⊔ h_step_29978) :
    ∃ P R : AuxNs536 (aux_sym_7932 p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × auxDef_230 ζ φ),
      P ∈ submoduleDef_45 p _ _ τ (τ (.inl (.inr (j, .inr 1))) + s' j + (n * k : ℕ) * s j) ∧
          P ∈ submoduleDef_45 p _ _ 1 k' ∧
      R ∈ submoduleDef_45 p _ _ 1 k' ∧
      q ∈ Submodule.span (aux_sym_7932 p) {ev (aux_sym_7932 p) _ x P} * aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n
          (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) => o.elim E (x ∘ .inl)) k' ⊔
        h_step_29978 * aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
            o.elim E (x ∘ .inl)) (((g + 2) ^ 12 : ℕ) : ℝ) ∧
      ev (aux_sym_7932 p) _ x (P - coeffDef_24 p (aux_sym_7932 p) n (.inr (j, .inr 0)) * R) ∈
        h_step_29978 * aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
            o.elim E (x ∘ .inl)) (((g + 2) ^ 12 : ℕ) : ℝ) := by
  classical
  have h_step_13127 : ∀ a, WittVector.map (algebraMap (aux_sym_7932 p) S) (c' (some a)) =
      WittVector.map (algebraMap (aux_sym_7932 p) S) (c' none) * WittVector.map (algebraMap (aux_sym_7932 p) S) (c a) :=
    fun a => by rw [hc a, map_mul]
  let cS : Option γ → WittVector p S := fun a => WittVector.map (algebraMap (aux_sym_7932 p) S) (c' a)
  let cc : γ → WittVector p S := fun a => WittVector.map (algebraMap (aux_sym_7932 p) S) (c a)
  let h_step_15101 : μ → aux_sym_311 ι φ → WittVector p S := fun i w => x (.inl (Sum.map id (fun w => (i, w)) w))
  have hspec : ∀ i (F : MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ),
      wittMvpolyRingHomDef p (aux_sym_7932 p) (x ∘ .inl) (specialize c' (rename (aux_sym_268 i) F)) = aux_sym_636 cS (h_step_15101 i) F := by
    intro i F
    rw [witt_alg_hom_of_mvpoly_lem_5]
    change eval₂ _ _ (rename _ F) = eval₂ _ _ F
    rw [eval₂_rename]
    congr 1
    funext w
    rcases w with a | o | w <;> rfl
  have aux_sym_2720 : ∀ (s : Finset μ)
      (F : μ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ),
      specialize c' (∏ i ∈ s, F i) = ∏ i ∈ s, specialize c' (F i) := fun s F =>
    map_prod (aeval (R := ℤ) (Sum.elim (fun g => C (c' g)) X)) F s
  have aux_sym_4595 : ∀ F G : MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ,
      specialize c' (F * G) = specialize c' F * specialize c' G := fun F G =>
    map_mul (aeval (R := ℤ) (Sum.elim (fun g => C (c' g)) X)) F G
  have aux_sym_8200 : (∏ i, aux_sym_636 cS (h_step_15101 i) (den i)) * E = 1 := by
    simpa only [aux_sym_2720, map_prod, hspec] using hE
  set h_step_22060 := E * ∏ i ∈ Finset.univ.erase j, aux_sym_636 cS (h_step_15101 i) (den i) with h_step_15687
  have h_step_4186 : aux_sym_636 cS (h_step_15101 j) (den j) * h_step_22060 = 1 := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => aux_sym_636 cS (h_step_15101 i) (den i))
      (Finset.mem_univ j)] at aux_sym_8200
    linear_combination aux_sym_8200
  have hw : ∀ l, x (.inr (j, l)) = h_step_22060 * aux_sym_636 cS (h_step_15101 j) (num j l) := fun l => by
    rw [hnum (j, l)]
    simp only [aux_sym_4595, aux_sym_2720, map_mul, map_prod, hspec]
    ring
  have hden : IsUnit (aux_sym_636 cS (h_step_15101 j) (den j)) := IsUnit.of_mul_eq_one _ h_step_4186
  have h_step_33510 : ∀ l, aux_sym_636 cS (h_step_15101 j) (den j) * x (.inr (j, l)) = aux_sym_636 cS (h_step_15101 j) (num j l) :=
      fun l => by
    rw [hw l]
    linear_combination aux_sym_636 cS (h_step_15101 j) (num j l) * h_step_4186
  obtain ⟨-, aux_sym_8526, h_step_17762⟩ := (hP j (WittVector p S) cS (h_step_15101 j)).2 cc t 0 h_step_13127 (fun l => hX l)
    (by simp [AuxNs5089.AuxNs334, mvpolyPolyEvalDef_14])
  obtain ⟨hz, hM⟩ := (h_step_17762 hden (fun l => x (.inr (j, l)))).1 h_step_33510
  simp only [AuxNs5089.AuxNs334, mvpolyPolyEvalDef_14, Polynomial.eval₂_C, pow_zero, mul_one] at aux_sym_8526 hz hM
  have hR : ∀ f, ∃ aux_sym_4259 ∈ submoduleDef_45 p (fun _ : ζ => n) (aux_sym_7932 p) 1 k, ∃ h_step_18135 ∈ h_step_29978,
      q = wittRingHomDef_4 p n S (aux_sym_9728 * aux_sym_636 cc t (𝒜.β j f)) *
        ev (aux_sym_7932 p) _ (fun i => aux_sym_9728 * aux_sym_636 cc t (𝒜.z j f i)) aux_sym_4259 + h_step_18135 := by
    intro f
    obtain ⟨a, ha, h_step_18135, h_step_6657, rfl⟩ := Submodule.mem_sup.1 (hq f)
    obtain ⟨z, ⟨aux_sym_4259, h_step_50592, rfl⟩, rfl⟩ := Submodule.mem_span_singleton_mul.1 ha
    exact ⟨aux_sym_4259, h_step_50592, h_step_18135, h_step_6657, rfl⟩
  choose R h_step_52766 π hπ h_step_14299 using hR
  obtain ⟨P, Q, h_step_14665, hP1, h_step_8187, aux_sym_1515⟩ := witt_option_eq_of_prime_lem aux_sym_8661 p n k hn j R h_step_52766 τ (s j) (s' j) (hτ j)
  have aux_sym_5944 : ∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
      x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * (aux_sym_9728 * aux_sym_636 cc t (𝒜.z j f i)) := by
    intro f b i
    have h1 : aux_sym_636 cc t 𝒜.D * x (.inr (j, some (f, b, i))) =
        x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * aux_sym_636 cc t (𝒜.z j f i) := hz f b i
    linear_combination aux_sym_9728 * h1 - x (.inr (j, some (f, b, i))) * h_step_10826
  obtain ⟨aux_sym_10432, h_step_41411⟩ := aux_sym_1515 S x (fun f i => aux_sym_9728 * aux_sym_636 cc t (𝒜.z j f i)) aux_sym_5944
  choose v aux_sym_6589 hvb using h_step_248 j
  have h_step_51704 : ∀ w : WittVector p S, wittCoeffDef_10 p n w = wittRingHomDef_4 p n S w := fun _ => rfl
  simp only [h_step_51704] at aux_sym_10432 h_step_41411
  have h_step_16967 := congrArg (wittRingHomDef_4 p n S) aux_sym_8526
  have hM' := congrArg (wittRingHomDef_4 p n S) hM
  simp only [auxDef_8776, map_mul, map_pow, map_prod, map_sum, map_add] at h_step_16967 hM'
  simp only [aux_sym_311.aux_decl_360, ite_true, ite_false, Bool.false_eq_true] at h_step_16967 hM'
  have hde : wittRingHomDef_4 p n S (aux_sym_636 cc t 𝒜.D) * wittRingHomDef_4 p n S aux_sym_9728 = 1 := by rw [← map_mul, h_step_10826, map_one]
  have h_step_55161 : wittRingHomDef_4 p n S (aux_sym_636 cS (h_step_15101 j) (den j)) * wittRingHomDef_4 p n S h_step_22060 = 1 := by
    rw [← map_mul, h_step_4186, map_one]
  obtain ⟨aux_sym_6793, aux_sym_4295⟩ := sum_eq_of_finset_prod_lem (A := n * k) (q := q) (d := wittRingHomDef_4 p n S (aux_sym_636 cc t 𝒜.D))
    (e := wittRingHomDef_4 p n S aux_sym_9728) (M := wittRingHomDef_4 p n S (x (.inl (.inr (j, .inr 1)))))
    (U := wittRingHomDef_4 p n S (x (.inl (.inr (j, .inr 0))))) (mu := wittRingHomDef_4 p n S (x (.inr (j, none))))
    (cof := wittRingHomDef_4 p n S (aux_sym_636 cS (h_step_15101 j) (cof j))) (x0 := wittRingHomDef_4 p n S (x (.inl (.inl none))))
    (den := wittRingHomDef_4 p n S (aux_sym_636 cS (h_step_15101 j) (den j))) (h_step_22060 := wittRingHomDef_4 p n S h_step_22060)
    (aux_sym_7206 := ev (aux_sym_7932 p) _ x P) (aux_sym_4007 := ev (aux_sym_7932 p) _ x Q)
    (y := fun f => wittRingHomDef_4 p n S (x (.inl (.inr (j, .inl (f, 2))))))
    (g := fun f => wittRingHomDef_4 p n S (x (.inl (.inr (j, .inl (f, 3))))))
    (n0 := fun f => wittRingHomDef_4 p n S (x (.inl (.inr (j, .inl (f, 0))))))
    (n1 := fun f => wittRingHomDef_4 p n S (x (.inl (.inr (j, .inl (f, 1))))))
    (b := fun f => wittRingHomDef_4 p n S (aux_sym_636 cc t (𝒜.β j f))) (v := v)
    (ρ := fun f => ev (aux_sym_7932 p) _ (fun i => aux_sym_9728 * aux_sym_636 cc t (𝒜.z j f i)) (R f)) (π := π)
    hde hvb h_step_55161 (fun f => by rw [h_step_14299 f, map_mul]) h_step_16967 hM' aux_sym_10432 h_step_41411
  set y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S :=
    fun o => o.elim E (x ∘ .inl)
  have hgen : ∀ l, wittRingHomDef_4 p n S (x (.inl l)) ∈ aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y 1 := fun l =>
    mem_of_witt_lem_16 y hn (aux_sym_280.aux_lem_29231 p (aux_sym_7932 p) n y (some l))
  have h_step_5022 : wittRingHomDef_4 p n S E ∈ aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y 1 :=
    mem_of_witt_lem_16 y hn (aux_sym_280.aux_lem_29231 p (aux_sym_7932 p) n y none)
  have aux_sym_8159 : ∀ i (F : MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ), F.totalDegree ≤ g →
      wittRingHomDef_4 p n S (aux_sym_636 cS (h_step_15101 i) F) ∈ aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y g := by
    intro i F hF
    rw [eval_eq_of_witt_mvpoly_lem]
    refine eval_mem_of_mvpoly_lem_5 y _ (fun a => ?_) F hF
    rcases a with a | w
    · exact aux_sym_280.aux_lem_8859 p (aux_sym_7932 p) n y zero_le_one (witt_alg_hom_mem_lem y (c' a))
    · exact hgen _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hμ : ((Finset.univ.erase j).card : ℝ) ≤ card μ := by exact_mod_cast Finset.card_le_univ _
  have h_step_21778 : wittRingHomDef_4 p n S h_step_22060 ∈ aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y (1 + card μ * g) := by
    rw [h_step_15687, map_mul, map_prod]
    refine aux_sym_280.aux_lem_8859 p (aux_sym_7932 p) n y ?_ (aux_sym_280.aux_mem_lem_1003 p (aux_sym_7932 p) n y h_step_5022
      (prod_mem_lem_14 y _ _ fun i _ => aux_sym_8159 i _ (hb i).1.1))
    have := mul_le_mul_of_nonneg_right hμ hg0
    linarith
  obtain ⟨hT, aux_sym_10464, h12, h_step_41701, aux_sym_969⟩ := 
    aux_le_lem_8312 (g := g) (n := n) (k := k) (c := card μ) (by omega) (by omega) (by omega) hk'
  have h_step_16535 : (g : ℝ) + ((n * k : ℕ) : ℝ) + (1 + card μ * g) ≤ ((g + 2) ^ 3 : ℕ) := by
    exact_mod_cast hT
  have h_step_4026 : (2 : ℝ) + ((n * k : ℕ) : ℝ) ≤ ((g + 2) ^ 3 : ℕ) := by exact_mod_cast aux_sym_10464
  have aux_sym_10700 : 2 * (((g + 2) ^ 3 : ℕ) : ℝ) + 2 * (((g + 2) ^ 8 : ℕ) : ℝ) ≤ ((g + 2) ^ 12 : ℕ) := by
    exact_mod_cast h12
  have h_step_27329 : (((g + 2) ^ 3 : ℕ) : ℝ) ≤ k' := by exact_mod_cast h_step_41701
  have rk : ((n * k + 2 : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast aux_sym_969
  have h_step_34649 : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have mono := aux_sym_280.aux_lem_8859 p (aux_sym_7932 p) n y
  have mul := fun {a b : ℝ} {u w : S} (hu : u ∈ aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y a)
    (hw : w ∈ aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y b) => aux_sym_280.aux_mem_lem_1003 p (aux_sym_7932 p) n y hu hw
  have aux_sym_5406 := fun (l : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
    aux_sym_280.aux_lem_4412 p (aux_sym_7932 p) n y (hgen l) (n * k)
  have hd : wittRingHomDef_4 p n S (aux_sym_636 cc t 𝒜.D) ∈ aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y ((g + 2) ^ 8 : ℕ) :=
    mem_of_witt_lem_16 y hn hDs
  have ho : wittRingHomDef_4 p n S (aux_sym_636 cS (h_step_15101 j) (cof j)) * wittRingHomDef_4 p n S
      (x (.inl (.inl none))) ^ (n * k) *
      wittRingHomDef_4 p n S h_step_22060 ∈ aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y ((g + 2) ^ 3 : ℕ) :=
    mono (by linarith) (mul (mul (aux_sym_8159 j _ (hb j).2.1.1) (aux_sym_5406 _)) h_step_21778)
  have h_step_53620 : wittRingHomDef_4 p n S (x (.inr (j, none))) ∈ aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y ((g + 2) ^ 3 : ℕ) := by
    rw [hw, map_mul]
    exact mono (by linarith) (mul h_step_21778 (aux_sym_8159 j _ ((hb j).2.2 none).1))
  have h_step_41736 : ∀ a b c : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2), wittRingHomDef_4 p n S (x (.inl a)) *
      wittRingHomDef_4 p n S (x (.inl b)) * wittRingHomDef_4 p n S (x (.inl c)) ^ (n * k) ∈
        aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y ((g + 2) ^ 3 : ℕ) := fun a b c =>
    mono (by linarith) (mul (mul (hgen a) (hgen b)) (aux_sym_5406 c))
  have hxb : ev (aux_sym_7932 p) _ x (coeffDef_24 p (aux_sym_7932 p) n (.inr (j, .inr 0))) =
      wittRingHomDef_4 p n S (x (.inl (.inr (j, .inr 0)))) :=
    aux_eq_lem_2330 hn x _
  refine ⟨P, Q, h_step_14665, aux_sym_3449 hP1 rk, aux_sym_3449 h_step_8187 rk, ?_, ?_⟩
  · rw [aux_sym_6793]
    refine add_mem (Submodule.mem_sup_left
        (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _)
      (mono h_step_27329 ho))) (Submodule.mem_sup_right (Submodule.sum_mem _ fun f _ =>
        Submodule.mul_mem_mul (hπ f) ?_))
    have h1 := mul (mul (mul ho (h_step_41736 (.inr (j, .inr 1)) (.inr (j, .inl (f, 2)))
        (.inr (j, .inl (f, 1)))))
      hd) (aux_sym_6589 f)
    simp only [mul_assoc] at h1 ⊢
    exact mono (by linarith) h1
  · rw [map_sub, map_mul, hxb, aux_sym_4295]
    refine neg_mem (Submodule.sum_mem _ fun f _ => Submodule.mul_mem_mul (hπ f) ?_)
    have h2 := h_step_41736 (.inr (j, .inr 1)) (.inr (j, .inl (f, 2))) (.inr (j, .inl (f, 1)))
    have h3 := h_step_41736 (.inr (j, .inr 0)) (.inr (j, .inl (f, 3))) (.inr (j, .inl (f, 0)))
    have h4 := mul (mul (mul (hgen (.inr (j, .inr 0))) h_step_53620) (hgen (.inr (j, .inl (f, 2)))))
      (aux_sym_5406 (.inr (j, .inl (f, 1))))
    have h5 : wittRingHomDef_4 p n S (x (.inl (.inr (j, .inr 1)))) * wittRingHomDef_4 p n S
        (x (.inl (.inr (j, .inl (f, 2))))) *
        wittRingHomDef_4 p n S (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) -
        wittRingHomDef_4 p n S (x (.inl (.inr (j, .inr 0)))) * wittRingHomDef_4 p n S
            (x (.inl (.inr (j, .inl (f, 3))))) *
          wittRingHomDef_4 p n S (x (.inl (.inr (j, .inl (f, 0))))) ^ (n * k) -
        wittRingHomDef_4 p n S (x (.inl (.inr (j, .inr 0)))) * wittRingHomDef_4 p n S (x (.inr (j, none))) *
          wittRingHomDef_4 p n S (x (.inl (.inr (j, .inl (f, 2))))) * wittRingHomDef_4 p n S
              (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) ∈
        aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y (2 * ((g + 2) ^ 3 : ℕ)) :=
      sub_mem (sub_mem (mono (by linarith) h2) (mono (by linarith) h3)) (mono (by linarith) h4)
    exact mono (by linarith) (mul (mul hd (aux_sym_6589 f)) h5)

end aux_sym_5167.AuxNs1036
