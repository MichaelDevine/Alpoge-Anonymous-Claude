import Proofs.WittSubspace.CoreArithmeticNs6DefsSum32

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat.CoreArithmeticNs6
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace WittSubspaceNs590

variable {p : ℕ} [Fact p.Prime] {ι : Type}

def IsPrimeCoeffLtPred (l : ι) : ConvexMeasureNs106 (fun _ : ι => 2) := ⟨(l, 0), by norm_num⟩

theorem mvpoly_poly_inj_eq_lem_24 : Function.Injective (IsPrimeCoeffLtPred : ι → ConvexMeasureNs106 (fun _ : ι => 2)) := fun l l' h => by
  simpa [IsPrimeCoeffLtPred] using congrArg (fun v : ConvexMeasureNs106 (fun _ : ι => 2) => v.1.1) h

theorem schemes_curves_eq_of_mvpoly_poly_lem_170 {R : Type} [CommRing R] {f g : MvPolynomial ι ℤ →+* R} (h : ∀ l, f (X l) = g (X l)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun c => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) c) h

theorem witt_subspace_mem_lem_394 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    IsSubmoduleAbsLePred p (fun _ : ι => 2) (AlgClosureLoc6 p) ω γ ≤ IsSubmoduleAbsLePred p (fun _ : ι => 2) (AlgClosureLoc6 p) ω γ' :=
  fun _ hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

theorem witt_subspace_mem_lem_580 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : ConvexMeasureNs280 p 2 ι) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω γ := by
  classical
  refine supp_iff_lem_50.2 fun a ha => ?_
  have ha0 : a = 0 := by
    by_contra h'
    exact (mem_support_iff.1 ha) (by simp [coeff_one, Ne.symm h'])
  subst ha0
  simpa [deg_ne_lem] using h

theorem sum_prod_mem_lem_224 {σ : Type} (S : Finset σ) {ω : ι → ℝ} (f : σ → ConvexMeasureNs280 p 2 ι) (c : σ → ℝ)
    (h : ∀ s ∈ S, f s ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω (c s)) : ∏ s ∈ S, f s ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω (∑ s ∈ S, c s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using witt_subspace_mem_lem_580 (p := p) (ω := ω) le_rfl
  | insert s S hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs]
    exact witt_subspace_mem_lem_190 (h s (Finset.mem_insert_self s S)) (ih fun t ht => h t (Finset.mem_insert_of_mem ht))

theorem coeff_eq_of_mvpoly_poly_lem_132 (g : MvPolynomial ι ℤ) :
    (symbol p 2 g).coeff 0 = rename IsPrimeCoeffLtPred (map (Int.castRingHom (AlgClosureLoc6 p)) g) := by
  have h : (WittVector.constantCoeff (p := p) (R := ConvexMeasureNs280 p 2 ι)).comp
      (eval₂Hom (Int.castRingHom _) (threeSiteGhzOrWittVar p (fun _ : ι => 2) (AlgClosureLoc6 p))) =
      (rename IsPrimeCoeffLtPred : MvPolynomial ι (AlgClosureLoc6 p) →ₐ[AlgClosureLoc6 p] ConvexMeasureNs280 p 2 ι).toRingHom.comp (map (Int.castRingHom (AlgClosureLoc6 p))) :=
    schemes_curves_eq_of_mvpoly_poly_lem_170 fun l => by simp [threeSiteGhzOrWittVar, IsPrimeCoeffLtPred, WittVector.constantCoeff_apply]
  have := RingHom.congr_fun h g
  simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    WittVector.constantCoeff_apply] at this
  exact this

theorem coeff_eq_of_mvpoly_poly_lem_106 (g : MvPolynomial ι ℤ) : (symbol p 2 g).coeff 0 ^ p = mvpolyPolySubmoduleDef_26 p 2 g := by
  have : CharP (ConvexMeasureNs280 p 2 ι) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ (AlgClosureLoc6 p)) p
  have h : (frobenius (ConvexMeasureNs280 p 2 ι) p).comp
      ((rename IsPrimeCoeffLtPred : MvPolynomial ι (AlgClosureLoc6 p) →ₐ[AlgClosureLoc6 p] ConvexMeasureNs280 p 2 ι).toRingHom.comp (map (Int.castRingHom (AlgClosureLoc6 p)))) =
      (IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) (AlgClosureLoc6 p)).toRingHom.comp (map (Int.castRingHom (AlgClosureLoc6 p))) :=
    schemes_curves_eq_of_mvpoly_poly_lem_170 fun l => by simp [IsPolynomialRingsExistsPred102, threeSiteGhzOrWittVar, IsPrimeCoeffLtPred, frobenius_def]
  rw [coeff_eq_of_mvpoly_poly_lem_132]
  simpa [frobenius_def, mvpolyPolySubmoduleDef_26] using RingHom.congr_fun h g

theorem witt_subspace_eq_lem_1984 (ω : ι → ℝ) (d : ι →₀ ℕ) :
    deg_ne_lem p ω (Finsupp.mapDomain IsPrimeCoeffLtPred d) = (d.sum fun l n => (n : ℝ) * ω l) / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  simp only [val_iff_lem_160, IsPrimeCoeffLtPred, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp
  ring

theorem coeff_mem_of_mvpoly_poly_lem_86 (ω : ι → ℝ) (g : MvPolynomial ι ℤ) (c : ℝ)
    (h : ∀ d ∈ g.support, (d.sum fun l n => (n : ℝ) * ω l) ≤ c) :
    (symbol p 2 g).coeff 0 ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω (c / p) := by
  classical
  rw [coeff_eq_of_mvpoly_poly_lem_132]
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [support_rename_of_injective mvpoly_poly_inj_eq_lem_24] at ha
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 ha
  rw [witt_subspace_eq_lem_1984]
  exact div_le_div_of_nonneg_right (h d (support_map_subset _ _ hd)) (Nat.cast_nonneg p)

theorem coeff_mem_of_mvpoly_poly_lem_92 (g : MvPolynomial ι ℤ) (hg : g.totalDegree ≤ 2) :
    (symbol p 2 g).coeff 0 ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (2 / p) := by
  refine coeff_mem_of_mvpoly_poly_lem_86 1 g 2 fun d hd => ?_
  have h := (le_totalDegree hd).trans hg
  have : ((d.sum fun _ e => e : ℕ) : ℝ) ≤ 2 := by exact_mod_cast h
  simpa [Finsupp.sum] using this

theorem coeff_mem_of_mvpoly_poly_lem_14 (w : ι → ℕ) (g : MvPolynomial ι ℤ) (m : ℕ)
    (hg : g.IsWeightedHomogeneous w m) :
    (symbol p 2 g).coeff 0 ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) (fun l => (w l : ℝ)) (m / p) := by
  refine coeff_mem_of_mvpoly_poly_lem_86 _ g m fun d hd => le_of_eq ?_
  have h := hg (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply] at h
  rw [← h]
  simp [Finsupp.sum]


section CoreArithmeticNs2844
variable (p) {σ 𝒲 κ : Type} [Fintype σ] (w : ι → ℕ) (g : σ → MvPolynomial ι ℤ) (m : σ → ℕ) (o : 𝒲 → σ → ℝ)
  (D : ℕ) (E : ℝ) (V : 𝒲 → ℝ)

def IsMvpolyPolySubmoduleLePred8 (t : ℕ) : Submodule (AlgClosureLoc6 p) (ConvexMeasureNs280 p 2 ι) :=
  ⨆ (a : σ → ℕ) (_ : ∑ s, a s ≤ t * (p * D)) (_ : ∀ v, (t : ℝ) * (V v * p) ≤ ∑ s, a s * o v s),
    Submodule.span (AlgClosureLoc6 p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} *
      (IsSubmoduleAbsLePred p _ _ 1 (t * D) ⊓ IsSubmoduleAbsLePred p _ _ (fun l => (w l : ℝ)) (t * E - (∑ s, a s * m s : ℕ) / p))

def mvpolyPolyDef_1310 (ρ : κ → MvPolynomial ι ℤ) (c : ℝ) : Submodule (AlgClosureLoc6 p) (ConvexMeasureNs280 p 2 ι) :=
  submoduleAbsDef_20 p (AlgClosureLoc6 p) 2 D (fun i => symbol p 2 (ρ i)) * IsSubmoduleAbsLePred p _ _ 1 c
end CoreArithmeticNs2844

variable {σ 𝒲 κ : Type} [Fintype σ] {w : ι → ℕ} {g : σ → MvPolynomial ι ℤ} {m : σ → ℕ} {o : 𝒲 → σ → ℝ}
  {D : ℕ} {E : ℝ} {V : 𝒲 → ℝ}

theorem witt_subspace_le_lem_1238 : submoduleMvpolyPolyDef_2 p w g m o D E V ≤ IsMvpolyPolySubmoduleLePred8 p w g m o D E V 1 := by
  refine iSup_le fun a => iSup_le fun h₁ => iSup_le fun h₂ => ?_
  refine le_iSup_of_le a (le_iSup_of_le (by simpa using h₁) (le_iSup_of_le (fun v => by simpa using h₂ v) ?_))
  simp

theorem submodule_le_lem_156 : (1 : ConvexMeasureNs280 p 2 ι) ∈ IsMvpolyPolySubmoduleLePred8 p w g m o D E V 0 := by
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simp)
    (Submodule.mem_iSup_of_mem (fun v => by simp) ?_))
  exact Submodule.mem_span_singleton_mul.2
    ⟨1, Submodule.mem_inf.2 ⟨witt_subspace_mem_lem_580 (by simp), witt_subspace_mem_lem_580 (by simp)⟩, by simp⟩

theorem witt_subspace_le_lem_292 (i j : ℕ) :
    IsMvpolyPolySubmoduleLePred8 p w g m o D E V i * IsMvpolyPolySubmoduleLePred8 p w g m o D E V j ≤ IsMvpolyPolySubmoduleLePred8 p w g m o D E V (i + j) := by
  simp only [IsMvpolyPolySubmoduleLePred8, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
  intro b hb₁ hb₂ a ha₁ ha₂
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
  obtain ⟨q', hq', rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  obtain ⟨hq₁, hq₂⟩ := Submodule.mem_inf.1 hq
  obtain ⟨h_step_hyp_27734, h_step_hyp_17264⟩ := Submodule.mem_inf.1 hq'
  refine Submodule.mem_iSup_of_mem (a + b) (Submodule.mem_iSup_of_mem ?_ (Submodule.mem_iSup_of_mem ?_ ?_))
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    calc _ ≤ i * (p * D) + j * (p * D) := add_le_add ha₁ hb₁
      _ = (i + j) * (p * D) := by ring
  · intro v
    have h₁ := ha₂ v
    have h₂ := hb₂ v
    simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith
  · refine Submodule.mem_span_singleton_mul.2 ⟨q * q', Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
    · exact witt_subspace_mem_lem_394 (le_of_eq (by push_cast; ring)) (witt_subspace_mem_lem_190 hq₁ h_step_hyp_27734)
    · refine witt_subspace_mem_lem_394 (le_of_eq ?_) (witt_subspace_mem_lem_190 hq₂ h_step_hyp_17264)
      simp only [Pi.add_apply, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, add_mul, Finset.sum_add_distrib]
      ring
    · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      ring

theorem witt_subspace_le_of_tot_deg_lem (hg : ∀ s, (g s).totalDegree ≤ 2) (t : ℕ) :
    IsMvpolyPolySubmoduleLePred8 p w g m o D E V t ≤ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (3 * t * D) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine iSup_le fun a => iSup_le fun h₁ => iSup_le fun _ => fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
  have hG := sum_prod_mem_lem_224 (p := p) Finset.univ (ω := 1) (fun s => (symbol p 2 (g s)).coeff 0 ^ a s)
    (fun s => a s * (2 / p)) fun s _ => abs_mem_lem_232 (coeff_mem_of_mvpoly_poly_lem_92 (g s) (hg s)) (a s)
  refine witt_subspace_mem_lem_394 ?_ (witt_subspace_mem_lem_190 hG (Submodule.mem_inf.1 hq).1)
  have h₁' : (∑ s, (a s : ℝ)) ≤ t * (p * D) := by exact_mod_cast h₁
  rw [← Finset.sum_mul]
  have h₂ : (∑ s, (a s : ℝ)) * (2 / p) ≤ 2 * t * D :=
    calc (∑ s, (a s : ℝ)) * (2 / p) ≤ (t * (p * D)) * (2 / p) := mul_le_mul_of_nonneg_right h₁' (by positivity)
      _ = 2 * t * D := by field_simp
  have h₃ : (0 : ℝ) ≤ t * D := by positivity
  linarith

theorem witt_subspace_mem_of_mvpoly_poly_lem_4 {ρ : κ → MvPolynomial ι ℤ} {c d : ℝ} {r q : ConvexMeasureNs280 p 2 ι} (hr : r ∈ mvpolyPolyDef_1310 p D ρ c)
    (hq : q ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 d) : r * q ∈ mvpolyPolyDef_1310 p D ρ (c + d) := by
  have : mvpolyPolyDef_1310 p D ρ c * IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 d ≤ mvpolyPolyDef_1310 p D ρ (c + d) := by
    rw [mvpolyPolyDef_1310, mul_assoc]
    exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun x hx y hy => witt_subspace_mem_lem_190 hx hy)
  exact this (Submodule.mul_mem_mul hr hq)

theorem mvpoly_poly_le_lem_208 {ρ : κ → MvPolynomial ι ℤ} {c c' : ℝ} (h : c ≤ c') : mvpolyPolyDef_1310 p D ρ c ≤ mvpolyPolyDef_1310 p D ρ c' :=
  mul_le_mul' le_rfl (witt_subspace_mem_lem_394 h)

theorem witt_subspace_le_of_mvpoly_poly_lem_40 {ρ : κ → MvPolynomial ι ℤ} {k : ℕ} (hk : D ≤ k) {c : ℝ} (hc : c ≤ k) :
    mvpolyPolyDef_1310 p D ρ c ≤ submodulePrimeDef_6 p 2 k ρ :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ (witt_subspace_mem_lem_394 (by exact_mod_cast hk)))) (witt_subspace_mem_lem_394 hc)

theorem witt_subspace_mem_of_witt_lem (hg : ∀ s, (g s).totalDegree ≤ 2) {ρ : κ → MvPolynomial ι ℤ} {x : ConvexMeasureNs280 p 2 ι}
    (hx : x ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 D) (hx' : x ∈ submoduleMvpolyPolyDef_2 p w g m o D E V ⊔ submodulePrimeDef_6 p 2 D ρ) (t : ℕ) :
    x ^ t ∈ IsMvpolyPolySubmoduleLePred8 p w g m o D E V t ⊔ mvpolyPolyDef_1310 p D ρ (3 * t * D) := by
  induction t with
  | zero => exact Submodule.mem_sup_left (by simpa using submodule_le_lem_156)
  | succ t ih =>
    obtain ⟨n, hn, r, hr, hnr⟩ := Submodule.mem_sup.1 ih
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hx'
    have hz' : z ∈ mvpolyPolyDef_1310 p D ρ D := hz
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h₁ : n * y ∈ IsMvpolyPolySubmoduleLePred8 p w g m o D E V (t + 1) := witt_subspace_le_lem_292 t 1 (Submodule.mul_mem_mul hn (witt_subspace_le_lem_1238 hy))
    have h₂ : z * n ∈ mvpolyPolyDef_1310 p D ρ (3 * ((t + 1 : ℕ) : ℝ) * D) :=
      mvpoly_poly_le_lem_208 (by push_cast; nlinarith) (witt_subspace_mem_of_mvpoly_poly_lem_4 hz' (witt_subspace_le_of_tot_deg_lem hg t hn))
    have h₃ : r * x ∈ mvpolyPolyDef_1310 p D ρ (3 * ((t + 1 : ℕ) : ℝ) * D) :=
      mvpoly_poly_le_lem_208 (by push_cast; nlinarith) (witt_subspace_mem_of_mvpoly_poly_lem_4 hr hx)
    have e : x ^ (t + 1) = n * y + (z * n + r * x) := by
      rw [pow_succ, ← hnr, ← hyz]
      ring
    rw [e]
    exact add_mem (Submodule.mem_sup_left h₁) (add_mem (Submodule.mem_sup_right h₂) (Submodule.mem_sup_right h₃))

theorem submodule_prod_le_of_mvpoly_poly_lem {g : Fin 6 → MvPolynomial ι ℤ} {m : Fin 6 → ℕ} {o : 𝒲 → Fin 6 → ℝ}
    (ho : ∀ v s, 0 ≤ o v s) (hg : ∀ s, (g s).totalDegree ≤ 2 ∧ (g s).IsWeightedHomogeneous w (m s)) {T k E' : ℕ}
    (hE : T * E ≤ E') (hk : 3 * T * D + 12 ≤ k) {use : Finset (Fin 6 → Fin (T * D + 1))}
    (h_step_hyp_24126 : ∀ ψ, (∀ v, T * V v - ∑ s, o v s ≤ ∑ s, (ψ s : ℕ) * o v s) → ψ ∈ use) :
    IsMvpolyPolySubmoduleLePred8 p w g m o D E V T ≤ ⨆ ψ ∈ use, Submodule.span (AlgClosureLoc6 p) {mvpolyPolySubmoduleDef_26 p 2 (∏ s, g s ^ (ψ s : ℕ))} *
      (IsSubmoduleAbsLePred p _ _ 1 k ⊓ IsSubmoduleAbsLePred p _ _ (fun l => (w l : ℝ)) ((E' : ℝ) - (∑ s, (ψ s : ℕ) * m s : ℕ))) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 hp0
  refine iSup_le fun a => iSup_le fun h₁ => iSup_le fun h₂ => fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
  obtain ⟨hq₁, hq₂⟩ := Submodule.mem_inf.1 hq
  have hψ : ∀ s, a s / p < T * D + 1 := fun s => Nat.lt_succ_of_le (Nat.div_le_of_le_mul (by
    calc a s ≤ ∑ s, a s := Finset.single_le_sum (fun s _ => Nat.zero_le (a s)) (Finset.mem_univ s)
      _ ≤ T * (p * D) := h₁
      _ = p * (T * D) := by ring))
  let ψ : Fin 6 → Fin (T * D + 1) := fun s => ⟨a s / p, hψ s⟩
  have log_height_le_lem_26 : ∀ s, a s = p * (ψ s : ℕ) + a s % p := fun s => (Nat.div_add_mod (a s) p).symm
  have hr : ∀ s, ((a s % p : ℕ) : ℝ) ≤ p := fun s => by exact_mod_cast (Nat.mod_lt _ hp0).le
  have hmem : ψ ∈ use := h_step_hyp_24126 ψ fun v => by
    have hle : ∑ s, (a s : ℝ) * o v s ≤ p * (∑ s, ((ψ s : ℕ) : ℝ) * o v s + ∑ s, o v s) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      have ha : (a s : ℝ) = p * ((ψ s : ℕ) : ℝ) + ((a s % p : ℕ) : ℝ) := by exact_mod_cast log_height_le_lem_26 s
      have := mul_le_mul_of_nonneg_right (hr s) (ho v s)
      rw [ha, add_mul]
      linarith
    have h₃ : (p : ℝ) * (T * V v) ≤ p * (∑ s, ((ψ s : ℕ) : ℝ) * o v s + ∑ s, o v s) :=
      calc (p : ℝ) * (T * V v) = T * (V v * p) := by ring
        _ ≤ _ := h₂ v
        _ ≤ _ := hle
    have h₄ := le_of_mul_le_mul_left h₃ hp
    linarith
  refine Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem hmem ?_)
  refine Submodule.mem_span_singleton_mul.2
    ⟨(∏ s, (symbol p 2 (g s)).coeff 0 ^ (a s % p)) * q, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine witt_subspace_mem_lem_394 ?_ (witt_subspace_mem_lem_190 (sum_prod_mem_lem_224 Finset.univ _ (fun s => ((a s % p : ℕ) : ℝ) * (2 / p))
      fun s _ => abs_mem_lem_232 (coeff_mem_of_mvpoly_poly_lem_92 (g s) (hg s).1) _) hq₁)
    have norm_le_lem_480 : ∀ s, ((a s % p : ℕ) : ℝ) * (2 / p) ≤ 2 := fun s =>
      calc ((a s % p : ℕ) : ℝ) * (2 / p) ≤ p * (2 / p) := mul_le_mul_of_nonneg_right (hr s) (by positivity)
        _ = 2 := by field_simp
    have hsum : ∑ s : Fin 6, ((a s % p : ℕ) : ℝ) * (2 / p) ≤ 12 :=
      calc _ ≤ ∑ _s : Fin 6, (2 : ℝ) := Finset.sum_le_sum fun s _ => norm_le_lem_480 s
        _ = 12 := by norm_num
    have hk' : (3 * T * D + 12 : ℝ) ≤ k := by exact_mod_cast hk
    have val_fld_256 : (0 : ℝ) ≤ T * D := by positivity
    linarith
  · refine witt_subspace_mem_lem_394 ?_ (witt_subspace_mem_lem_190 (sum_prod_mem_lem_224 Finset.univ _ (fun s => ((a s % p : ℕ) : ℝ) * (m s / p))
      fun s _ => abs_mem_lem_232 (coeff_mem_of_mvpoly_poly_lem_14 w (g s) (m s) (hg s).2) _) hq₂)
    have hsplit : ((∑ s, a s * m s : ℕ) : ℝ) =
        p * ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) + ∑ s, ((a s % p : ℕ) : ℝ) * m s := by
      have : ∑ s, a s * m s = p * ∑ s, (ψ s : ℕ) * m s + ∑ s, (a s % p) * m s := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        conv_lhs => rw [log_height_le_lem_26 s]
        ring
      rw [this]
      push_cast
      ring
    have h_sum_hyp_14 : ∑ s, ((a s % p : ℕ) : ℝ) * (m s / p) = (∑ s, ((a s % p : ℕ) : ℝ) * m s) / p := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit, h_sum_hyp_14]
    have key : (∑ s, ((a s % p : ℕ) : ℝ) * m s) / p + (T * E - (p * ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) +
        ∑ s, ((a s % p : ℕ) : ℝ) * m s) / p) = T * E - ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) := by
      field_simp
      ring
    linarith
  · have deriv_coeff_nat_deg_le_lem_6 : ∀ s, (symbol p 2 (g s)).coeff 0 ^ a s =
        mvpolyPolySubmoduleDef_26 p 2 (g s) ^ (ψ s : ℕ) * (symbol p 2 (g s)).coeff 0 ^ (a s % p) := fun s => by
      rw [← coeff_eq_of_mvpoly_poly_lem_106, ← pow_mul, ← pow_add, ← log_height_le_lem_26 s]
    have hb : mvpolyPolySubmoduleDef_26 p 2 (∏ s, g s ^ (ψ s : ℕ)) = ∏ s, mvpolyPolySubmoduleDef_26 p 2 (g s) ^ (ψ s : ℕ) := by
      simp only [mvpolyPolySubmoduleDef_26, map_prod, map_pow]
    rw [hb, Finset.prod_congr rfl fun s _ => deriv_coeff_nat_deg_le_lem_6 s, Finset.prod_mul_distrib]
    ring

end WittSubspaceNs590

open WittSubspaceNs590 in
theorem witt_subspace_eq_lem_836 : WittSubspaceNs590 := by
  intro p _ ι κ 𝒲 w ρ g m o D T k E' E V Λ P use ho hg hΛ hmem hE hk h_step_hyp_24126
  have hx := witt_subspace_mem_of_witt_lem (fun s => (hg s).1) hΛ hmem T
  have deriv_coeff_nat_deg_le_lem_6 : mvpolyPolySubmoduleDef_26 p 2 (Λ ^ T) * P ^ T = (mvpolyPolySubmoduleDef_26 p 2 Λ * P) ^ T := by
    rw [mul_pow]
    simp only [mvpolyPolySubmoduleDef_26, map_pow]
  unfold ArtinGaloisNs134
  rw [deriv_coeff_nat_deg_le_lem_6]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rw [pow_zero]
    exact Submodule.mem_sup_left (submodule_prod_le_of_mvpoly_poly_lem ho hg hE hk h_step_hyp_24126 submodule_le_lem_156)
  · have h_eq_hyp_7178 : D ≤ k := by nlinarith
    have hc : (3 * (T : ℝ) *    D) ≤ k := by exact_mod_cast (by omega : 3 * T * D ≤ k)
    exact sup_le_sup (submodule_prod_le_of_mvpoly_poly_lem   ho hg hE hk h_step_hyp_24126) (witt_subspace_le_of_mvpoly_poly_lem_40 h_eq_hyp_7178 hc) hx

end Arithmetic2.Flat.CoreArithmeticNs6
