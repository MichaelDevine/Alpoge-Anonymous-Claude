import Proofs.Norm.TraceNorm2
import Proofs.WittVector.WittMvpolySubmodule91
import Proofs.WittVector.WittMvpolyPolyEq31

open MvPolynomial
noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_5167.aux_sym_9444 (aux_decl_936)

private theorem aux_le_lem_2256 (x y : ℕ) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((x : ℤ) - y)]

private theorem aux_le_lem_1115 {a s m k : ℕ} (h : s + (m + 1) ≤ a) :
    aux_decl_936 (s + 1) m ((m + 1) * k + 1) + 2 * (s + 1) * (m + 1) ≤ aux_sym_6031 a k := by
  obtain ⟨A, hA⟩ : ∃ A, A = a + k + 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (s + 1) * m := ⟨_, rfl⟩
  have hA2 : 2 ≤ A := by omega
  have hr : s + 1 ≤ a := by omega
  have hm : m + 1 ≤ a := by omega
  have hsq : a * a + 2 ≤ A ^ 2 := by
    have : a * a + 2 ≤ (a + k + 2) ^ 2 := by nlinarith
    rwa [← hA] at this
  have hak : a * k + 2 ≤ A ^ 2 := by
    have : a * k + 2 ≤ (a + k + 2) ^ 2 := by nlinarith
    rwa [← hA] at this
  have h1 : (s + 1) * (m + 1) + 2 ≤ A ^ 2 :=
    (Nat.add_le_add_right (Nat.mul_le_mul hr hm) 2).trans hsq
  have aux_sym_1068 : (m + 1) * k ≤ a * k := Nat.mul_le_mul_right k hm
  have h2 : (m + 1) * k + 1 ≤ A ^ 2 := by omega
  have h4 : (m + 1) * k + 1 + 1 ≤ A ^ 2 := by omega
  have htA : t ≤ A ^ 2 := by
    have : t ≤ a * a := ht ▸ Nat.mul_le_mul hr (by omega)
    omega
  have h3 : t.factorial ≤ (A ^ 2) ^ t := (Nat.factorial_le_pow t).trans (Nat.pow_le_pow_left htA t)
  have h5 : ((m + 1) * k + 1 + 1) ^ t ≤ (A ^ 2) ^ t := Nat.pow_le_pow_left h4 t
  have aux_sym_8200 : aux_decl_936 (s + 1) m ((m + 1) * k + 1) ≤ A ^ (4 + 4 * t) := by
    unfold aux_decl_936
    rw [← ht]
    calc ((s + 1) * (m + 1) + 2) * ((m + 1) * k + 1) * t.factorial * ((m + 1) * k + 1 + 1) ^ t
        ≤ A ^ 2 * A ^ 2 * (A ^ 2) ^ t * (A ^ 2) ^ t :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h5
      _ = A ^ (4 + 4 * t) := by ring
  have aux_sym_1264 : 2 * (s + 1) * (m + 1) ≤ A ^ (4 + 4 * t) := by
    have aux_sym_10106 : A ^ 4 ≤ A ^ (4 + 4 * t) := Nat.pow_le_pow_right (by omega) (by omega)
    have h7 : 2 * A ^ 2 ≤ A ^ 2 * A ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have h_step_21241 : 2 * (s + 1) * (m + 1) ≤ 2 * A ^ 2 := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 (by omega)
    calc 2 * (s + 1) * (m + 1) ≤ A ^ 2 * A ^ 2 := h_step_21241.trans h7
      _ = A ^ 4 := by ring
      _ ≤ A ^ (4 + 4 * t) := aux_sym_10106
  have aux_sym_4200 : 5 + 4 * t ≤ (a + 10) ^ 2 := by
    have h_step_256 := aux_le_lem_2256 (s + 1) m
    have h_step_42554 : (s + 1 + m) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h_step_11541 : a ^ 2 + 5 ≤ (a + 10) ^ 2 := by nlinarith
    rw [ht]
    omega
  calc aux_decl_936 (s + 1) m ((m + 1) * k + 1) + 2 * (s + 1) * (m + 1)
      ≤ 2 * A ^ (4 + 4 * t) := by omega
    _ ≤ A * A ^ (4 + 4 * t) := Nat.mul_le_mul_right _ hA2
    _ = A ^ (5 + 4 * t) := by ring
    _ ≤ A ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) aux_sym_4200
    _ = aux_sym_6031 a k := by rw [hA]; rfl

private theorem aux_le_lem_4986 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : G b ≤ G^[9] b := by
  have aux_sym_8526 : id ≤ G := fun x => by
    have h1 : a + x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    have h2 : aux_sym_6031 a x ≤ G x := hG.2 x
    unfold aux_sym_6031 at h2
    change x ≤ G x
    omega
  rw [Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le aux_sym_8526 8 (G b)

private theorem aux_mem_lem_2688 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {γ : ℝ} {A : aux_sym_8528.auxDef_4972 K n σ} (hA : A ∈ submoduleDef_85
        p _ K 1 γ) :
    rename (AuxNs5543.auxDef_5219 n e) A ∈ submoduleDef_85 p _ K 1 γ := by
  refine aux_iff_lem_956.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := AuxNs5543.finsupp_of_mvpoly_lem he hb
  rw [AuxNs5543.finsupp_eq_lem_122, Pi.one_comp]
  exact aux_iff_lem_956.1 hA a ha

private theorem mem_of_prime_lem_77 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {c : ℝ} {A R : aux_sym_8528.auxDef_4972 K n σ} (hR : R ∈
        aux_sym_7393 p c A) :
    aux_sym_8528.aux_decl_258 p K n e R ∈ aux_sym_7393 p c (aux_sym_8528.aux_decl_258 p K n e A) := by
  have hle : aux_sym_7393 p c A ≤ (aux_sym_7393 p c (aux_sym_8528.aux_decl_258 p K n e A)).comap (aux_sym_8528.aux_decl_258 p K n
      e).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AuxNs5543.finsupp_eq_lem_109 p K he]
    refine Ideal.subset_span ⟨_, ?_, rfl⟩
    rw [AuxNs5543.finsupp_eq_lem_122, Pi.one_comp]
    exact hI
  exact hle hR

theorem aux_lem_3422 : auxDef_7573 := by
  intro clear elim a G G' aux_sym_5024 s n k hsn hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set κ := aux_decl_936 (s + 1) m ((m + 1) * k + 1) with h_step_27772
  refine ⟨κ + 2 * (s + 1) * (m + 1),
    (aux_le_lem_1115 hsn).trans
      ((aux_sym_5024.1.2 k).trans ((aux_le_lem_4986 aux_sym_5024.1 k).trans (aux_sym_5024.2 k))),
    fun p _ hp K _ _ _ Q h_step_17208 h_step_17065 => ?_⟩
  classical
  obtain ⟨Qs, h_step_24991, aux_sym_446⟩ := clear p K (Fin s) (m + 1) k Q hn h_step_17065
  have h_step_50796 : ev K _ (AuxNs6637.optionDef_35 p K s (m + 1)) Qs = Q := by
    have h1 := aux_sym_446 (aux_sym_8528.auxDef_4972 K (m + 1) (Fin s)) 1 (aux_sym_3790 p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, aux_eq_lem_5603] at h1
    exact h1
  have h_step_33900 : Qs ≠ 0 := fun h => h_step_17208 (by rw [← h_step_50796, h, map_zero])
  have he : Function.Injective (finSuccEquiv s).symm := (finSuccEquiv s).symm.injective
  have aux_sym_7719 : Function.Injective (finSuccEquiv s) := (finSuccEquiv s).injective
  have h_step_14939 :
      aux_sym_8528.aux_decl_258 p K (m + 1) (finSuccEquiv s) (aux_sym_8528.aux_decl_258 p K (m + 1) (finSuccEquiv
          s).symm Qs) = Qs := by
    rw [AuxNs5543.aux_eq_lem_10633, AuxNs5543.aux_eq_lem_10633, rename_rename]
    convert rename_id_apply Qs
    funext v
    exact Subtype.ext (Prod.ext (by simp [AuxNs5543.auxDef_5219]) rfl)
  have h_step_54612 : aux_sym_8528.aux_decl_258 p K (m + 1) (finSuccEquiv s).symm Qs ≠ 0 := fun h0 =>
    h_step_33900 (by rw [← h_step_14939, h0, map_zero])
  have h_step_21835 : aux_sym_8528.aux_decl_258 p K (m + 1) (finSuccEquiv s).symm Qs ∈ submoduleDef_85 p _ K 1 (((m + 1) * k :
      ℕ) : ℝ) := by
    rw [AuxNs5543.aux_eq_lem_10633]
    exact aux_mem_lem_2688 he h_step_24991
  obtain ⟨h', δ, h_step_3607, h_step_16351, h_step_22942, h_step_42330⟩ := elim p K (s + 1) m ((m + 1) * k + 1)
    (aux_sym_8528.aux_decl_258 p K (m + 1) (finSuccEquiv s).symm Qs) (((m + 1) * k : ℕ) : ℝ) (by omega)
    (lt_of_le_of_lt (Nat.le_add_right _ _) hp) h_step_54612 h_step_21835 (by push_cast; linarith)
  set h := rename (finSuccEquiv s) h' with h_step_41166
  have aux_sym_8602 : h ≠ 0 := fun h0 =>
    h_step_3607 ((rename_injective _ aux_sym_7719).eq_iff.1 (h0.trans (map_zero _).symm))
  have hhom : h.IsHomogeneous δ := h_step_16351.rename_isHomogeneous
  have h_step_26455 : aux_sym_2528 p (fun _ : Option (Fin s) => m + 1) K h ∈
      aux_sym_7393 p (((2 * ((s + 1) * m) + 1 + (s + 1) : ℕ) : ℝ)) Qs := by
    have h1 := mem_of_prime_lem_77 (p := p) (K := K) (n := m + 1) aux_sym_7719 h_step_42330
    rw [h_step_14939, AuxNs5543.eq_of_mvpoly_lem_95] at h1
    convert h1 using 2
    push_cast
    ring
  have h_step_26873 := submodule_le_lem_8 h_step_24991 (mem_of_mvpoly_lem_114 (fun _ => hn) hhom) h_step_26455
  obtain ⟨aux_sym_4881, hG⟩ : ∃ aux_sym_4881 : Set (aux_sym_8528.auxDef_4972 K (m + 1) (Fin s)), aux_sym_4881 = {x | ∃ J : aux_sym_87
      fun _ : Fin s => m + 1,
      aux_sym_377 p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ submoduleDef_45 p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        x = A * D p K J Q} :=
    ⟨_, rfl⟩
  set c := 2 * ((s + 1) * m) + 1 + (s + 1) with hc
  have hc0 : c ≤ 2 * (s + 1) * (m + 1) := by rw [hc]; nlinarith
  have key : ∀ I : aux_sym_87 fun _ : Option (Fin s) => m + 1, aux_sym_377 p 1 I ≤ ((c : ℕ) : ℝ) →
      ∀ A ∈ submoduleDef_45 p (fun _ : Option (Fin s) => m + 1) K 1 (δ : ℝ),
      ev K _ (AuxNs6637.optionDef_35 p K s (m + 1)) (D p K I Qs * A) ∈ Submodule.span K
          aux_sym_4881 := by
    intro I hI A hA
    have hw := AuxNs6637.finsupp_le_lem_20 (p := p) hn hI
    obtain ⟨t, cf, aux_sym_4200, hcf⟩ := AuxNs6637.finset_finsupp_ne_zero_of_witt_lem (k := k) aux_sym_446 I
    rw [map_mul, aux_sym_4200, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases h_step_15598 : cf J = 0
    · rw [h_step_15598, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hcf J h_step_15598
    have hA' : A ∈ submoduleDef_45 p _ K 1 (κ : ℝ) :=
      aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hA a ha).trans (by exact_mod_cast h_step_22942)
    have h1 : cf J ∈ submoduleDef_45 p _ K 1 ((c : ℕ) : ℝ) := AuxNs6637.aux_mem_lem_1207 hn hcF
        (hJI.trans hw)
    have h2 := aux_sym_3570 h1 (AuxNs6637.mem_of_option_lem_4 hn hA')
    refine Submodule.subset_span ?_
    rw [hG]
    refine ⟨J, (AuxNs6637.le_of_finsupp_lem hn (hJI.trans hw)).trans
        (by exact_mod_cast hc0),
      cf J * ev K _ (AuxNs6637.optionDef_35 p K s (m + 1)) A,
      aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h2 a ha).trans ?_, by ring⟩
    have : c + κ ≤ κ + 2 * (s + 1) * (m + 1) := by omega
    exact_mod_cast this
  have hσ : ev K _ (AuxNs6637.optionDef_35 p K s (m + 1)) (aux_sym_2528 p
      (fun _ : Option (Fin s) => m + 1) K h) ∈
      Submodule.span K aux_sym_4881 := by
    refine (Submodule.span_le
      (p := (Submodule.span K aux_sym_4881).comap (ev K _ (AuxNs6637.optionDef_35 p K s (m +
          1))).toLinearMap)).2 ?_ h_step_26873
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [AuxNs6637.option_of_mvpoly_lem_5 hn] at hσ
  subst hG
  obtain ⟨r, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : aux_sym_87 fun _ : Fin s => m + 1, aux_sym_377 p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ submoduleDef_45 p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        (g i : aux_sym_8528.auxDef_4972 K (m + 1) (Fin s)) = A * D p K J Q := fun i => (g i).2
  choose J aux_sym_5952 A hA hgA using hg
  refine ⟨r, J,
      fun i => f i • A i, AuxNs6637.aux_sym_3584 K s h,
          AuxNs6637.ne_zero_of_mvpoly_option_lem_4 hhom aux_sym_8602,
    (AuxNs6637.mvpoly_le_of_option_lem_6 hhom).trans (h_step_22942.trans (Nat.le_add_right _ _)),
        ?_,
    fun i => ⟨aux_sym_5952 i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end aux_sym_4781.aux_sym_9190.AuxNs896
