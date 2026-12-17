import Proofs.WittVector.WittMvpolySubmodule66

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat.AuxNs21
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxNs3547

variable {p : ℕ} [Fact p.Prime] {ι : Type}

def aux_sym_1010 (l : ι) : aux_sym_384 (fun _ : ι => 2) := ⟨(l, 0), by norm_num⟩

theorem aux_injective_lem_275 : Function.Injective (aux_sym_1010 : ι → aux_sym_384 (fun _ : ι => 2)) := fun l l' h => by
  simpa [aux_sym_1010] using congrArg (fun v : aux_sym_384 (fun _ : ι => 2) => v.1.1) h

theorem eq_of_mvpoly_ring_hom_lem_61 {R : Type} [CommRing R] {f g : MvPolynomial ι ℤ →+* R} (h : ∀ l, f (X l) = g (X l)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun c => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) c) h

theorem aux_sym_6652 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    submoduleDef_45 p (fun _ : ι => 2) (aux_sym_7932 p) ω γ ≤ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_7932 p) ω γ' :=
  fun _ hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

theorem aux_mem_lem_2416 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : AuxNs1114 p 2 ι) ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω γ := by
  classical
  refine aux_sym_6919.2 fun a ha => ?_
  have ha0 : a = 0 := by
    by_contra h'
    exact (mem_support_iff.1 ha) (by simp [coeff_one, Ne.symm h'])
  subst ha0
  simpa [aux_sym_377] using h

theorem prod_mem_lem_31 {σ : Type} (S : Finset σ) {ω : ι → ℝ} (f : σ → AuxNs1114 p 2 ι) (c : σ → ℝ)
    (h : ∀ s ∈ S, f s ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω (c s)) : ∏ s ∈ S, f s ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω (∑ s ∈ S, c s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using aux_mem_lem_2416 (p := p) (ω := ω) le_rfl
  | insert s S hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs]
    exact aux_sym_3570 (h s (Finset.mem_insert_self s S)) (ih fun t ht => h t (Finset.mem_insert_of_mem ht))

theorem coeff_eq_of_mvpoly_lem_27 (g : MvPolynomial ι ℤ) :
    (symbol p 2 g).coeff 0 = rename aux_sym_1010 (map (Int.castRingHom (aux_sym_7932 p)) g) := by
  have h : (WittVector.constantCoeff (p := p) (R := AuxNs1114 p 2 ι)).comp
      (eval₂Hom (Int.castRingHom _) (aux_sym_3790 p (fun _ : ι => 2) (aux_sym_7932 p))) =
      (rename aux_sym_1010 : MvPolynomial ι (aux_sym_7932 p) →ₐ[aux_sym_7932 p] AuxNs1114 p 2 ι).toRingHom.comp (map (Int.castRingHom (aux_sym_7932 p))) :=
    eq_of_mvpoly_ring_hom_lem_61 fun l => by simp [aux_sym_3790, aux_sym_1010, WittVector.constantCoeff_apply]
  have := RingHom.congr_fun h g
  simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    WittVector.constantCoeff_apply] at this
  exact this

theorem coeff_eq_of_mvpoly_lem_21 (g : MvPolynomial ι ℤ) : (symbol p 2 g).coeff 0 ^ p = aux_sym_9980 p 2 g := by
  have : CharP (AuxNs1114 p 2 ι) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ (aux_sym_7932 p)) p
  have h : (frobenius (AuxNs1114 p 2 ι) p).comp
      ((rename aux_sym_1010 : MvPolynomial ι (aux_sym_7932 p) →ₐ[aux_sym_7932 p] AuxNs1114 p 2 ι).toRingHom.comp (map (Int.castRingHom (aux_sym_7932 p)))) =
      (aux_sym_2528 p (fun _ : ι => 2) (aux_sym_7932 p)).toRingHom.comp (map (Int.castRingHom (aux_sym_7932 p))) :=
    eq_of_mvpoly_ring_hom_lem_61 fun l => by simp [aux_sym_2528, aux_sym_3790, aux_sym_1010, frobenius_def]
  rw [coeff_eq_of_mvpoly_lem_27]
  simpa [frobenius_def, aux_sym_9980] using RingHom.congr_fun h g

theorem finsupp_sum_eq_lem_23 (ω : ι → ℝ) (d : ι →₀ ℕ) :
    aux_sym_377 p ω (Finsupp.mapDomain aux_sym_1010 d) = (d.sum fun l n => (n : ℝ) * ω l) / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [aux_sym_377, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  simp only [aux_sym_3308, aux_sym_1010, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp
  ring

theorem coeff_mem_of_mvpoly_sum_lem (ω : ι → ℝ) (g : MvPolynomial ι ℤ) (c : ℝ)
    (h : ∀ d ∈ g.support, (d.sum fun l n => (n : ℝ) * ω l) ≤ c) :
    (symbol p 2 g).coeff 0 ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω (c / p) := by
  classical
  rw [coeff_eq_of_mvpoly_lem_27]
  refine aux_sym_6919.2 fun a ha => ?_
  rw [support_rename_of_injective aux_injective_lem_275] at ha
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 ha
  rw [finsupp_sum_eq_lem_23]
  exact div_le_div_of_nonneg_right (h d (support_map_subset _ _ hd)) (Nat.cast_nonneg p)

theorem coeff_mem_of_mvpoly_lem_23 (g : MvPolynomial ι ℤ) (hg : g.totalDegree ≤ 2) :
    (symbol p 2 g).coeff 0 ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (2 / p) := by
  refine coeff_mem_of_mvpoly_sum_lem 1 g 2 fun d hd => ?_
  have h := (le_totalDegree hd).trans hg
  have : ((d.sum fun _ e => e : ℕ) : ℝ) ≤ 2 := by exact_mod_cast h
  simpa [Finsupp.sum] using this

theorem coeff_mem_of_mvpoly_lem_7 (w : ι → ℕ) (g : MvPolynomial ι ℤ) (m : ℕ)
    (hg : g.IsWeightedHomogeneous w m) :
    (symbol p 2 g).coeff 0 ∈ submoduleDef_45 p _ (aux_sym_7932 p) (fun l => (w l : ℝ)) (m / p) := by
  refine coeff_mem_of_mvpoly_sum_lem _ g m fun d hd => le_of_eq ?_
  have h := hg (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply] at h
  rw [← h]
  simp [Finsupp.sum]


section AuxNs4866
variable (p) {σ 𝒲 κ : Type} [Fintype σ] (w : ι → ℕ) (g : σ → MvPolynomial ι ℤ) (m : σ → ℕ) (o : 𝒲 → σ → ℝ)
  (D : ℕ) (E : ℝ) (V : 𝒲 → ℝ)

def submoduleCoeffISupDef_2 (t : ℕ) : Submodule (aux_sym_7932 p) (AuxNs1114 p 2 ι) :=
  ⨆ (a : σ → ℕ) (_ : ∑ s, a s ≤ t * (p * D)) (_ : ∀ v, (t : ℝ) * (V v * p) ≤ ∑ s, a s * o v s),
    Submodule.span (aux_sym_7932 p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} *
      (submoduleDef_45 p _ _ 1 (t * D) ⊓ submoduleDef_45 p _ _ (fun l => (w l : ℝ)) (t * E - (∑ s, a s * m s : ℕ) / p))

def mvpolyDef_315 (ρ : κ → MvPolynomial ι ℤ) (c : ℝ) : Submodule (aux_sym_7932 p) (AuxNs1114 p 2 ι) :=
  aux_sym_8787 p (aux_sym_7932 p) 2 D (fun i => symbol p 2 (ρ i)) * submoduleDef_45 p _ _ 1 c
end AuxNs4866

variable {σ 𝒲 κ : Type} [Fintype σ] {w : ι → ℕ} {g : σ → MvPolynomial ι ℤ} {m : σ → ℕ} {o : 𝒲 → σ → ℝ}
  {D : ℕ} {E : ℝ} {V : 𝒲 → ℝ}

theorem aux_le_lem_9821 : mvpolySubmoduleCoeffDef p w g m o D E V ≤ submoduleCoeffISupDef_2 p w g m o D E V 1 := by
  refine iSup_le fun a => iSup_le fun h₁ => iSup_le fun h₂ => ?_
  refine le_iSup_of_le a (le_iSup_of_le (by simpa using h₁) (le_iSup_of_le (fun v => by simpa using h₂ v) ?_))
  simp

theorem aux_mem_lem_1509 : (1 : AuxNs1114 p 2 ι) ∈ submoduleCoeffISupDef_2 p w g m o D E V 0 := by
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simp)
    (Submodule.mem_iSup_of_mem (fun v => by simp) ?_))
  exact Submodule.mem_span_singleton_mul.2
    ⟨1, Submodule.mem_inf.2 ⟨aux_mem_lem_2416 (by simp), aux_mem_lem_2416 (by simp)⟩, by simp⟩

theorem aux_le_lem_2387 (i j : ℕ) :
    submoduleCoeffISupDef_2 p w g m o D E V i * submoduleCoeffISupDef_2 p w g m o D E V j ≤ submoduleCoeffISupDef_2 p w g m o D E V (i + j) := by
  simp only [submoduleCoeffISupDef_2, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
  intro b hb₁ hb₂ a ha₁ ha₂
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
  obtain ⟨q', hq', rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  obtain ⟨hq₁, hq₂⟩ := Submodule.mem_inf.1 hq
  obtain ⟨h_step_24518, h_step_15235⟩ := Submodule.mem_inf.1 hq'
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
    · exact aux_sym_6652 (le_of_eq (by push_cast; ring)) (aux_sym_3570 hq₁ h_step_24518)
    · refine aux_sym_6652 (le_of_eq ?_) (aux_sym_3570 hq₂ h_step_15235)
      simp only [Pi.add_apply, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, add_mul, Finset.sum_add_distrib]
      ring
    · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      ring

theorem le_of_mvpoly_lem_92 (hg : ∀ s, (g s).totalDegree ≤ 2) (t : ℕ) :
    submoduleCoeffISupDef_2 p w g m o D E V t ≤ submoduleDef_45 p _ (aux_sym_7932 p) 1 (3 * t * D) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine iSup_le fun a => iSup_le fun h₁ => iSup_le fun _ => fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
  have hG := prod_mem_lem_31 (p := p) Finset.univ (ω := 1) (fun s => (symbol p 2 (g s)).coeff 0 ^ a s)
    (fun s => a s * (2 / p)) fun s _ => aux_mem_lem_1507 (coeff_mem_of_mvpoly_lem_23 (g s) (hg s)) (a s)
  refine aux_sym_6652 ?_ (aux_sym_3570 hG (Submodule.mem_inf.1 hq).1)
  have h₁' : (∑ s, (a s : ℝ)) ≤ t * (p * D) := by exact_mod_cast h₁
  rw [← Finset.sum_mul]
  have h₂ : (∑ s, (a s : ℝ)) * (2 / p) ≤ 2 * t * D :=
    calc (∑ s, (a s : ℝ)) * (2 / p) ≤ (t * (p * D)) * (2 / p) := mul_le_mul_of_nonneg_right h₁' (by positivity)
      _ = 2 * t * D := by field_simp
  have h₃ : (0 : ℝ) ≤ t * D := by positivity
  linarith

theorem mem_of_mvpoly_lem_5 {ρ : κ → MvPolynomial ι ℤ} {c d : ℝ} {r q : AuxNs1114 p 2 ι} (hr : r ∈ mvpolyDef_315 p D ρ c)
    (hq : q ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 d) : r * q ∈ mvpolyDef_315 p D ρ (c + d) := by
  have : mvpolyDef_315 p D ρ c * submoduleDef_45 p _ (aux_sym_7932 p) 1 d ≤ mvpolyDef_315 p D ρ (c + d) := by
    rw [mvpolyDef_315, mul_assoc]
    exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun x hx y hy => aux_sym_3570 hx hy)
  exact this (Submodule.mul_mem_mul hr hq)

theorem le_of_mvpoly_lem_104 {ρ : κ → MvPolynomial ι ℤ} {c c' : ℝ} (h : c ≤ c') : mvpolyDef_315 p D ρ c ≤ mvpolyDef_315 p D ρ c' :=
  mul_le_mul' le_rfl (aux_sym_6652 h)

theorem le_of_mvpoly_lem_108 {ρ : κ → MvPolynomial ι ℤ} {k : ℕ} (hk : D ≤ k) {c : ℝ} (hc : c ≤ k) :
    mvpolyDef_315 p D ρ c ≤ submoduleDef_112 p 2 k ρ :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ (aux_sym_6652 (by exact_mod_cast hk)))) (aux_sym_6652 hc)

theorem aux_lem_26 (hg : ∀ s, (g s).totalDegree ≤ 2) {ρ : κ → MvPolynomial ι ℤ} {x : AuxNs1114 p 2 ι}
    (hx : x ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 D) (hx' : x ∈ mvpolySubmoduleCoeffDef p w g m o D E V ⊔ submoduleDef_112 p 2 D ρ) (t : ℕ) :
    x ^ t ∈ submoduleCoeffISupDef_2 p w g m o D E V t ⊔ mvpolyDef_315 p D ρ (3 * t * D) := by
  induction t with
  | zero => exact Submodule.mem_sup_left (by simpa using aux_mem_lem_1509)
  | succ t ih =>
    obtain ⟨n, hn, r, hr, hnr⟩ := Submodule.mem_sup.1 ih
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hx'
    have hz' : z ∈ mvpolyDef_315 p D ρ D := hz
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h₁ : n * y ∈ submoduleCoeffISupDef_2 p w g m o D E V (t + 1) := aux_le_lem_2387 t 1 (Submodule.mul_mem_mul hn (aux_le_lem_9821 hy))
    have h₂ : z * n ∈ mvpolyDef_315 p D ρ (3 * ((t + 1 : ℕ) : ℝ) * D) :=
      le_of_mvpoly_lem_104 (by push_cast; nlinarith) (mem_of_mvpoly_lem_5 hz' (le_of_mvpoly_lem_92 hg t hn))
    have h₃ : r * x ∈ mvpolyDef_315 p D ρ (3 * ((t + 1 : ℕ) : ℝ) * D) :=
      le_of_mvpoly_lem_104 (by push_cast; nlinarith) (mem_of_mvpoly_lem_5 hr hx)
    have e : x ^ (t + 1) = n * y + (z * n + r * x) := by
      rw [pow_succ, ← hnr, ← hyz]
      ring
    rw [e]
    exact add_mem (Submodule.mem_sup_left h₁) (add_mem (Submodule.mem_sup_right h₂) (Submodule.mem_sup_right h₃))

theorem submodule_i_sup_le_of_mvpoly_lem {g : Fin 6 → MvPolynomial ι ℤ} {m : Fin 6 → ℕ} {o : 𝒲 → Fin 6 → ℝ}
    (ho : ∀ v s, 0 ≤ o v s) (hg : ∀ s, (g s).totalDegree ≤ 2 ∧ (g s).IsWeightedHomogeneous w (m s)) {T k E' : ℕ}
    (hE : T * E ≤ E') (hk : 3 * T * D + 12 ≤ k) {use : Finset (Fin 6 → Fin (T * D + 1))}
    (h_step_21375 : ∀ ψ, (∀ v, T * V v - ∑ s, o v s ≤ ∑ s, (ψ s : ℕ) * o v s) → ψ ∈ use) :
    submoduleCoeffISupDef_2 p w g m o D E V T ≤ ⨆ ψ ∈ use, Submodule.span (aux_sym_7932 p) {aux_sym_9980 p 2 (∏ s, g s ^ (ψ s : ℕ))} *
      (submoduleDef_45 p _ _ 1 k ⊓ submoduleDef_45 p _ _ (fun l => (w l : ℝ)) ((E' : ℝ) - (∑ s, (ψ s : ℕ) * m s : ℕ))) := by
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
  have aux_sym_2075 : ∀ s, a s = p * (ψ s : ℕ) + a s % p := fun s => (Nat.div_add_mod (a s) p).symm
  have hr : ∀ s, ((a s % p : ℕ) : ℝ) ≤ p := fun s => by exact_mod_cast (Nat.mod_lt _ hp0).le
  have hmem : ψ ∈ use := h_step_21375 ψ fun v => by
    have hle : ∑ s, (a s : ℝ) * o v s ≤ p * (∑ s, ((ψ s : ℕ) : ℝ) * o v s + ∑ s, o v s) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      have ha : (a s : ℝ) = p * ((ψ s : ℕ) : ℝ) + ((a s % p : ℕ) : ℝ) := by exact_mod_cast aux_sym_2075 s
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
  · refine aux_sym_6652 ?_ (aux_sym_3570 (prod_mem_lem_31 Finset.univ _ (fun s => ((a s % p : ℕ) : ℝ) * (2 / p))
      fun s _ => aux_mem_lem_1507 (coeff_mem_of_mvpoly_lem_23 (g s) (hg s).1) _) hq₁)
    have aux_sym_4352 : ∀ s, ((a s % p : ℕ) : ℝ) * (2 / p) ≤ 2 := fun s =>
      calc ((a s % p : ℕ) : ℝ) * (2 / p) ≤ p * (2 / p) := mul_le_mul_of_nonneg_right (hr s) (by positivity)
        _ = 2 := by field_simp
    have hsum : ∑ s : Fin 6, ((a s % p : ℕ) : ℝ) * (2 / p) ≤ 12 :=
      calc _ ≤ ∑ _s : Fin 6, (2 : ℝ) := Finset.sum_le_sum fun s _ => aux_sym_4352 s
        _ = 12 := by norm_num
    have hk' : (3 * T * D + 12 : ℝ) ≤ k := by exact_mod_cast hk
    have aux_sym_812 : (0 : ℝ) ≤ T * D := by positivity
    linarith
  · refine aux_sym_6652 ?_ (aux_sym_3570 (prod_mem_lem_31 Finset.univ _ (fun s => ((a s % p : ℕ) : ℝ) * (m s / p))
      fun s _ => aux_mem_lem_1507 (coeff_mem_of_mvpoly_lem_7 w (g s) (m s) (hg s).2) _) hq₂)
    have hsplit : ((∑ s, a s * m s : ℕ) : ℝ) =
        p * ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) + ∑ s, ((a s % p : ℕ) : ℝ) * m s := by
      have : ∑ s, a s * m s = p * ∑ s, (ψ s : ℕ) * m s + ∑ s, (a s % p) * m s := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        conv_lhs => rw [aux_sym_2075 s]
        ring
      rw [this]
      push_cast
      ring
    have h_step_3089 : ∑ s, ((a s % p : ℕ) : ℝ) * (m s / p) = (∑ s, ((a s % p : ℕ) : ℝ) * m s) / p := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit, h_step_3089]
    have key : (∑ s, ((a s % p : ℕ) : ℝ) * m s) / p + (T * E - (p * ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) +
        ∑ s, ((a s % p : ℕ) : ℝ) * m s) / p) = T * E - ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) := by
      field_simp
      ring
    linarith
  · have aux_sym_5406 : ∀ s, (symbol p 2 (g s)).coeff 0 ^ a s =
        aux_sym_9980 p 2 (g s) ^ (ψ s : ℕ) * (symbol p 2 (g s)).coeff 0 ^ (a s % p) := fun s => by
      rw [← coeff_eq_of_mvpoly_lem_21, ← pow_mul, ← pow_add, ← aux_sym_2075 s]
    have hb : aux_sym_9980 p 2 (∏ s, g s ^ (ψ s : ℕ)) = ∏ s, aux_sym_9980 p 2 (g s) ^ (ψ s : ℕ) := by
      simp only [aux_sym_9980, map_prod, map_pow]
    rw [hb, Finset.prod_congr rfl fun s _ => aux_sym_5406 s, Finset.prod_mul_distrib]
    ring

end AuxNs3547

open AuxNs3547 in
theorem aux_lem_7808 : AuxNs3547 := by
  intro p _ ι κ 𝒲 w ρ g m o D T k E' E V Λ P use ho hg hΛ hmem hE hk h_step_21375
  have hx := aux_lem_26 (fun s => (hg s).1) hΛ hmem T
  have aux_sym_5406 : aux_sym_9980 p 2 (Λ ^ T) * P ^ T = (aux_sym_9980 p 2 Λ * P) ^ T := by
    rw [mul_pow]
    simp only [aux_sym_9980, map_pow]
  unfold AuxNs562
  rw [aux_sym_5406]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rw [pow_zero]
    exact Submodule.mem_sup_left (submodule_i_sup_le_of_mvpoly_lem ho hg hE hk h_step_21375 aux_mem_lem_1509)
  · have h_step_41247 : D ≤ k := by nlinarith
    have hc : (3 * (T : ℝ) *    D) ≤ k := by exact_mod_cast (by omega : 3 * T * D ≤ k)
    exact sup_le_sup (submodule_i_sup_le_of_mvpoly_lem   ho hg hE hk h_step_21375) (le_of_mvpoly_lem_108 h_step_41247 hc) hx

end aux_sym_5167.Flat.AuxNs21
