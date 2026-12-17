import Proofs.Scheme.SchemeNumberFieldMvpoly3
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff9

set_option autoImplicit false
noncomputable section
namespace AuxNs893.A
open aux_sym_9078 MvPolynomial aux_sym_3620 aux_sym_3620.U.AuxNs6788

section
variable {K : Type} [Field K] [Algebra K ℂ] {σ : Type} [Fintype σ]
theorem aux_sym_226 {P : MvPolynomial σ K} {k : ℕ} (h : P.IsHomogeneous k) (t : ℂ) (x : σ → ℂ) :
    aeval (t • x) P = t ^ k * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = k := by
    rw [← h (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]; ring
theorem aux_lem_614 {S : Set ℂ} {x : σ → ℂ} (hx : ∀ i, x i ∈ S) {P : MvPolynomial σ K} {e : ℕ} (h : P.totalDegree ≤ e) :
    aeval x P ∈ Submodule.span K (insert 1 S) ^ e := by
  have h1 : (1 : ℂ) ∈ Submodule.span K (insert 1 S) := Submodule.subset_span (.inl rfl)
  rw [aeval_def, eval₂_eq']
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have h2 : ∑ i, d i ≤ e := by
    have := (le_totalDegree hd).trans h
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h2
  clear h h2
  rw [pow_add, ← mul_one (∏ i, _), ← Finset.prod_pow_eq_pow_sum]
  refine Submodule.mul_mem_mul ?_ (by simpa using Submodule.pow_mem_pow _ h1 n)
  classical
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => simpa using Submodule.one_le.1 le_rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (Submodule.subset_span (.inr (hx a))) _) ih
theorem mvpoly_alg_hom_eq_lem_43 {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) (y : ℂ) (x : Fin n → ℂ) :
    aeval (Fin.cons y x : Fin (n + 1) → ℂ) P = (finSuccEquiv K n P).eval₂ (aeval x : MvPolynomial (Fin n) K →ₐ[K] ℂ) y := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]
theorem mvpoly_coeff_le_lem_38 {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) (k : ℕ) :
    ((finSuccEquiv K n P).coeff k).totalDegree ≤ P.totalDegree := by
  by_cases h : (finSuccEquiv K n P).coeff k = 0
  · simp [h]
  · exact (Nat.le_add_right _ k).trans (totalDegree_coeff_finSuccEquiv_add_le P k h)
end

theorem lift {σ : Type} (K : Subfield ℂ) {P : MvPolynomial σ ℂ} {k : ℕ} (h : ∀ m, P.coeff m ∈ K) (hk : P.IsHomogeneous k) :
    ∃ P' : MvPolynomial σ K, P'.IsHomogeneous k ∧ (P' = 0 → P = 0) ∧ ∀ x : σ → ℂ, aeval x P' = eval x P := by
  classical
  have e : map (algebraMap K ℂ) (∑ m ∈ P.support, monomial m (⟨P.coeff m, h m⟩ : K)) = P := by
    rw [map_sum]; conv_rhs => rw [P.as_sum]
    exact Finset.sum_congr rfl fun m _ => map_monomial _ _ _
  refine ⟨_, IsHomogeneous.of_map (algebraMap K ℂ).injective (e.symm ▸ hk), fun h0 => by rw [← e, h0, map_zero], fun x => ?_⟩
  rw [aeval_def, ← eval_map, e]


variable {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}
def aux_sym_2730 (n : ℕ) : ℕ := 2 ^ ((n + 5) * (n + 1)) * (n + 1) ^ 2
theorem aux_le_lem_9040 (n : ℕ) : 32 * (n + 1) ^ 2 ≤ aux_sym_2730 n :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (show 5 ≤ _ by nlinarith))
omit [Fintype κ] in
theorem AuxNs6861.mono {w ω ω' : ℕ} {W : Set A} (h : AuxNs6861 θ w ω W) (l : ω ≤ ω') : AuxNs6861 θ w ω' W := fun c =>
  let ⟨P, a, ⟨⟨k, b, d⟩, e⟩, f⟩ := h c; ⟨P, a, ⟨⟨k, b.trans l, d⟩, e⟩, f⟩
omit [Fintype κ] in
theorem aux_sym_3433 {ω ω' : ℕ} {W : Set A} (h : AuxNs6792 Y θ Set.univ ω W) (l : ω ≤ ω') : AuxNs6792 Y θ Set.univ ω' W :=
  let ⟨𝒢, a, b⟩ := h; ⟨𝒢, fun P hP => let ⟨⟨k, c, d⟩, e⟩ := a P hP; ⟨⟨k, c.trans l, d⟩, e⟩, b⟩
omit [Fintype κ] in
theorem aux_lem_25890 {ω : ℕ} {W W' : Set A} (h : AuxNs6792 Y θ Set.univ ω W) (h' : AuxNs6792 Y θ Set.univ ω W') :
    AuxNs6792 Y θ Set.univ ω (W ∩ W') := by
  obtain ⟨𝒢, a, rfl⟩ := h
  obtain ⟨𝒢', b, rfl⟩ := h'
  exact ⟨𝒢 ∪ 𝒢', fun P hP => hP.elim (a P) (b P), Set.ext fun τ =>
    ⟨fun h => ⟨h.1.1, fun P hP => hP.elim (h.1.2 P) (h.2.2 P)⟩,
      fun h => ⟨⟨h.1, fun P hP => h.2 P (.inl hP)⟩, h.1, fun P hP => h.2 P (.inr hP)⟩⟩⟩

theorem aux_lem_21834 (fx : aux_sym_4831) (aux_sym_1403 : F.AuxNs400 Y θ 𝒯) {W : Set A} (hW : F.auxDef_14139 Y (F.aux_sym_4243 θ) W) {ω : ℕ}
    (hω : Fintype.card κ + 2 ≤ ω) (hd : AuxNs6861 θ (F.dim Y (F.aux_sym_4243 θ) W) ω W) {y : κ → ℂ} (aux_sym_3129 : y ≠ 0)
    (h : ∀ P, AuxNs781 Set.univ (ω ^ aux_sym_2730 (Fintype.card κ)) P → (∀ τ ∈ W, eval (θ τ) P = 0) → aeval y P = 0)
    {f : MvPolynomial κ ℂ} {d : ℕ} (hf : f.IsHomogeneous d) (f1 : ∀ τ ∈ W, eval (θ τ) f = 0) : aeval y f = 0 := by
  classical
  obtain ⟨τ₀, h₀⟩ := hW.2.1
  have sub : W ⊆ Y := by obtain ⟨T, -, e⟩ := hW.1; rw [e]; exact Set.sep_subset _ _
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (aux_sym_1403.ne τ₀ (sub h₀))
  obtain ⟨pr, hz, -⟩ := ((fx.fld_710 _ _ _ _ _ aux_sym_1403).2 c₀).1 W hW ⟨τ₀, h₀, hc⟩
  have h_step_21256 : F.dim Y (F.aux_sym_4243 θ) W = _ := (fx.fld_1818 _ _ _ _ _ aux_sym_1403).2 W c₀ hW ⟨τ₀, h₀, hc⟩
  obtain ⟨a1, a2, -⟩ := fx.fld_917 _ _ pr
  obtain ⟨j, hj⟩ := (a1 _).1 h_step_21256.le
  rw [← h_step_21256] at a2
  have mem : ∀ P, (∀ τ ∈ W, θ τ c₀ ≠ 0 → aeval (F.aux_sym_138 θ c₀ τ) P = 0) → P ∈ F.aux_sym_3151 θ c₀ W :=
    fun P h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, a, rfl⟩; exact h τ a.1 a.2)
  have aux_sym_1305 := aux_sym_9213 hf c₀ f1
  generalize F.aux_sym_3151 θ c₀ W = 𝔭 at pr hz hj mem aux_sym_1305
  generalize F.dim Y (F.aux_sym_4243 θ) W = w at j hj a2 hd
  have ev : ∀ P, aeval (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) P = 0 ↔ P ∈ 𝔭 := fun P => by
    rw [← comp_aeval_apply, aeval_X_left_apply]; exact Ideal.Quotient.eq_zero_iff_mem
  refine by_contra fun aux_sym_10730 => ?_
  let e : Fin (w + 2) ≃ Option (Option (Fin w)) := (_root_.finSuccEquiv _).trans (_root_.finSuccEquiv w).optionCongr
  obtain ⟨n, n1, f', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_sym_3620.X.mvpoly_card_ne_zero_of_option_lem (k := ℂ) (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) (fun o => o.elim c₀ j)
    (Ideal.Quotient.eq.2 (mem _ fun τ _ a => by simp [F.aux_sym_138, a]))
    (fun P a => hj P ((ev _).1 (by rw [aeval_rename]; exact a))) (b := ω) (by omega)
    (fun a => by
      obtain ⟨P, p2, ⟨⟨m, m1, aux_sym_1112⟩, -⟩, aux_sym_2364⟩ := hd fun i => (e i).elim a fun o => o.elim c₀ j
      refine ⟨m, m1, rename e P,
        (map_ne_zero_iff _ (rename_injective _ e.injective)).2 p2, aux_sym_1112.rename_isHomogeneous, ?_⟩
      have := (ev _).2 (mem (rename (fun i => (e i).elim a fun o => o.elim c₀ j) P) fun τ a1 _ => by
        have := aux_sym_3620.X.of_mvpoly_lem_378 aux_sym_1112 (θ τ c₀)⁻¹ (θ τ ∘ fun i => (e i).elim a fun o => o.elim c₀ j)
        rw [show aeval (θ τ ∘ _) P = 0 from aux_sym_2364 τ a1, mul_zero] at this
        rw [aeval_rename, ← this]; congr 2; ext i; exact div_eq_inv_mul _ _)
      rw [aeval_rename] at this ⊢
      exact this) aux_sym_3129 hf ((ev f).2 aux_sym_1305) aux_sym_10730

  refine aux_sym_5404 (h f' ⟨⟨n, n1.trans ?_, aux_sym_8407⟩, fun _ => trivial⟩ fun τ hτ => (hz.ge hτ).2 f' ((ev f').1 aux_sym_6691) n aux_sym_8407)
  have k := aux_le_lem_9040 (Fintype.card κ)
  generalize Fintype.card κ = N at *
  have h5 : (w + 1 + 1) * ((w + 1 + 1) * 1) * (N * ω) + 1 ≤ ω ^ 5 :=
    calc _ ≤ ω * (ω * 1) * (ω * ω) + 1 := by gcongr <;> omega
      _ ≤ ω ^ 4 * 2 := by have := Nat.pow_pos (n := 4) (show 0 < ω by omega); nlinarith
      _ ≤ ω ^ 4 * ω := by gcongr; omega
  calc _ ≤ ω * (ω ^ N * (ω ^ 5) ^ (N + 1)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left h5 _).trans (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (by omega))))
    _ = ω ^ (6 * (N + 1)) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem aux_sym_1960 (fx : aux_sym_4831) (aux_sym_1403 : F.AuxNs400 Y θ 𝒯) {W : Set A} (hW : F.auxDef_14139 Y (F.aux_sym_4243 θ) W) {ω : ℕ}
    (hω : Fintype.card κ + 2 ≤ ω) (hd : AuxNs6861 θ (F.dim Y (F.aux_sym_4243 θ) W) ω W) : AuxNs6792 Y θ Set.univ (ω ^ aux_sym_2730 (Fintype.card κ)) W := by
  obtain ⟨T, t1, t2⟩ := hW.1
  refine ⟨{P | AuxNs781 Set.univ (ω ^ aux_sym_2730 (Fintype.card κ)) P ∧ ∀ τ ∈ W, eval (θ τ) P = 0}, fun P h => h.1,
    Set.Subset.antisymm (fun τ h => ⟨(t2.le h).1, fun P p => p.2 τ h⟩) fun τ h => t2.ge ⟨h.1, fun f hf => ?_⟩⟩
  obtain ⟨k, P, a, -, rfl⟩ := t1 hf
  exact aux_lem_21834 fx aux_sym_1403 hW hω hd (aux_sym_1403.ne τ h.1) (fun Q b c => h.2 Q ⟨b, c⟩) a fun σ s => (t2.le s).2 _ hf

theorem card_lem_120 (fx : aux_sym_4831) (aux_sym_1403 : F.AuxNs400 Y θ 𝒯) (hW : F.auxDef_14139 Y (F.aux_sym_4243 θ) Y) {ω : ℕ} (hω : Fintype.card κ + 2 ≤ ω)
    (hd : AuxNs6861 θ (F.dim Y (F.aux_sym_4243 θ) Y) ω Y) : AuxNs2290 Y θ 𝒯 (ω ^ aux_sym_2730 (Fintype.card κ)) := fun c₀ => by
  refine ⟨insert (X c₀ - 1) {P | AuxNs781 Set.univ (ω ^ aux_sym_2730 (Fintype.card κ)) P ∧ ∀ τ ∈ Y, eval (θ τ) P = 0}, ?_,
    fun T hT x a b => ?_⟩
  · rintro f (rfl | ⟨⟨⟨k, aux_sym_5336, aux_sym_5555⟩, -⟩, h⟩)
    · refine ⟨(totalDegree_sub _ _).trans (by simpa using Nat.one_le_pow (aux_sym_2730 (Fintype.card κ)) ω (by omega)), ?_⟩
      rintro _ ⟨τ, hτ, rfl⟩
      simp [F.aux_sym_138, hτ.2]
    · exact ⟨aux_sym_5555.totalDegree_le.trans aux_sym_5336, aux_sym_9213 aux_sym_5555 c₀ h⟩
  · have x1 : x c₀ = 1 := by simpa [sub_eq_zero] using a _ (.inl rfl)
    have x0 : x ≠ 0 := fun h => by simp [h] at x1
    obtain ⟨τ, hτ, s, -, rfl⟩ := aux_sym_1403.image x x0 ⟨T, hT, b⟩ fun k P p1 p2 =>
      aux_lem_21834 fx aux_sym_1403 hW hω hd x0 (fun Q b c => a Q (.inr ⟨b, c⟩)) p1 p2
    have h0 : θ τ c₀ ≠ 0 := fun h => by simp [h] at x1
    refine ⟨τ, hτ, h0, _root_.funext fun c => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul] at x1 ⊢
    rw [F.aux_sym_138, div_eq_iff h0]; linear_combination (-θ τ c) * x1

abbrev aux_sym_7783 (Y : Set A) (θ : A → κ → ℂ) (V W : Set A) : Prop := Maximal (fun W => F.auxDef_14139 Y (F.aux_sym_4243 θ) W ∧ W ⊆ V) W

theorem aux_lem_32065 (fx : aux_sym_4831) (hM : F.AuxNs400 Y θ 𝒯) {b δ : ℕ} (hE : AuxNs2290 Y θ 𝒯 b) (hb : b + 1 ≤ δ) (hn : Fintype.card κ + 2 ≤ δ)
    {V : Set A} (hV : AuxNs6792 Y θ Set.univ δ V) : {W | aux_sym_7783 Y θ V W}.ncard ≤ δ ^ aux_sym_2730 (Fintype.card κ) ∧
      ∀ W, aux_sym_7783 Y θ V W → AuxNs6861 θ (F.dim Y (F.aux_sym_4243 θ) W) (δ ^ aux_sym_2730 (Fintype.card κ)) W := by
  obtain ⟨𝒢, g1, hV⟩ := hV
  have e := Fintype.equivFin κ
  generalize Fintype.card κ = n at e hn ⊢
  have sY : ∀ W, aux_sym_7783 Y θ V W → W ⊆ Y := fun W h τ t => (hV.le (h.1.2 t)).1
  choose! q aux_sym_1323 aux_sym_1492 aux_sym_4257 using fun W (h : aux_sym_7783 Y θ V W) => aux_decl_194 fx hM e h.1.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ d → 1 ≤ d → (∀ W, aux_sym_7783 Y θ V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ d ∧ (∀ F ∈ Fs, AuxNs3786.aux_sym_7508 ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) d
        Finset.univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | aux_sym_7783 Y θ V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 aux_sym_6438 =>
    ⟨{G}, (Finset.card_singleton G).trans_le a3, fun F hF => by
      rw [Finset.mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, Finset.subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, Finset.mem_singleton_self G, aux_sym_6438 W h l⟩⟩
  obtain ⟨-, t2, aux_sym_9222⟩ := AuxNs3786.aux_lem_14579 (AuxNs3786.aux_lem_3640 AuxNs3786.AuxNs1677 AuxNs3786.AuxNs3448) n δ ⊤ (fun x => x)
    (q '' {W | aux_sym_7783 Y θ V W}) (by omega) (by omega) monotone_id (fun _ => le_rfl) (Set.forall_mem_image.2 aux_sym_1323)
    fun d p hd hp hR => by
      by_cases ex : ∃ W, aux_sym_7783 Y θ V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (Finset.notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W, h, l⟩ := ex
      obtain ⟨τ, hτ⟩ := h.1.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, -⟩ := aux_sym_118 fx hM hE (show b + 1 ≤ d by omega) e hp hR hτ (sY _ h hτ) l.le (aux_sym_4257 _ h)
      · exact one G a1 a2 (by omega) fun W h l => a3 _ W (sY W h) (aux_sym_1492 W h) (aux_sym_4257 W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · have c1 : W ⊆ V' := of_complex_lem_571 v1.1 h.1.1.1 fun Q k a b => (aux_sym_4257 W h Q k a).1 (l.le ((v2 Q k a).2 b))
        have c2 : V' ⊆ W := h.2 ⟨v1, fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => by
          obtain ⟨⟨k, -, aux_sym_5555⟩, -⟩ := g1 P a
          exact (v2 P k aux_sym_5555).1 (c P a) σ s⟩⟩ c1
        exact absurd (aux_sym_8340 (aux_sym_1492 W h) (aux_sym_4257 W h) (c1.antisymm c2 ▸ v2)) l.not_ge
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, aux_sym_5336, aux_sym_5555⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (aux_sym_5555.totalDegree_le.trans (by omega)))
          (by omega) fun W h _ => (aux_sym_4257 W h P k aux_sym_5555).2 fun σ s => (hV.le (h.1.2 s)).2 P a
  have eq : ∀ {W W' r}, F.auxDef_14139 Y (F.aux_sym_4243 θ) W → F.auxDef_14139 Y (F.aux_sym_4243 θ) W' → AuxNs346 θ e r W → AuxNs346 θ e r W' → W = W' :=
    fun a b c d => (of_complex_lem_571 b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (of_complex_lem_571 a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | aux_sym_7783 Y θ V W} := fun W h W' h' z => eq h.1.1 h'.1.1 (aux_sym_4257 W h) (z ▸ aux_sym_4257 W' h')
  have u : ((fun e => e ^ 2 ^ (n + 5))^[n + 1] δ) ^ (n + 1) ^ 2 = δ ^ aux_sym_2730 n := by
    rw [pow_iterate, ← pow_mul, ← pow_mul, aux_sym_2730]
  have aux_sym_8753 : δ ≤ δ ^ aux_sym_2730 n := Nat.le_self_pow (by unfold aux_sym_2730; positivity) _
  refine ⟨(inj.ncard_image.ge.trans t2).trans u.le, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := aux_sym_118 fx hM hE (hb.trans aux_sym_8753) e (aux_sym_1323 W h) (AuxNs3786.R.of_mvpoly_ideal_lem_37
    ((Nat.le_self_pow (by positivity) _).trans u.le) (aux_sym_9222 _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (aux_sym_4257 W h)
  · exact absurd (a3 _ W (sY W h) (aux_sym_1492 W h) (aux_sym_4257 W h) le_rfl) a1
  · obtain rfl := eq h.1.1 v1 (aux_sym_4257 W h) v2
    intro c
    obtain ⟨e', P, p1, p2, ⟨⟨k, aux_sym_5336, aux_sym_5555⟩, aux_sym_838⟩, aux_sym_2364⟩ := v3 c
    exact ⟨P, p2, ⟨⟨k, aux_sym_5336.trans (Nat.cast_le.1 p1), aux_sym_5555⟩, aux_sym_838⟩, aux_sym_2364⟩

end AuxNs893.A
