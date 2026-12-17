import Proofs.Scheme.SchemeMvpolyRingHomDefs
import Proofs.Scheme.SchemeMvpolyPolyEq8

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace AuxNs1671
open MvPolynomial Filter aux_sym_9078.F
open aux_sym_2832 (AuxStruct184 aux_sym_6675 aux_sym_332 aux_sym_4696 subfieldComplexDef_11 AuxNs6773 mem_of_complex_lem_189 aux_lem_14958 aux_lem_18486 of_complex_lem_416 eventually_filter_exists_lem_3)
namespace AuxNs576
variable {S S' : AuxNs576} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {p a : ℕ → S.A} {q q' x : S.A}
abbrev aux_decl_322 (S : AuxNs576) (K : Subfield ℂ) (p : S.A) : Set S.A := aux_decl_367 S.X S.θ K p
theorem aux_decl_452 (S : AuxNs576) : mvpolyComplexCoeffDef_7 S.θ aux_sym_4014 S.X := (S.spec.sub _ S.spec.top).2
theorem AuxNs6770.aux_sym_208 (h : S.AuxNs6770 K 𝒰 p q) {V : Set S.A} (hV : aux_sym_223 S.X (mvpolyComplexCoeffDef_14 S.θ K) V)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ V) : q ∈ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact ⟨h.1, fun f hf => (h.2 f (hT hf)).2 (e.mono fun _ y => y.2 f hf)⟩
theorem AuxNs6770.aux_decl_322 (h : S.AuxNs6770 K 𝒰 p q) (h' : S.AuxNs6770 K 𝒰 p q') : q' ∈ S.aux_decl_322 K q := ⟨h'.1, fun f hf e => (h'.2 f hf).2 ((h.2 f hf).1 e)⟩
theorem eventually_filter_iff_of_mvpoly_lem_2 {σ : Type} {x : ℕ → σ → ℂ} {ξ : σ → ℂ} (h : AuxNs6773 K 𝒰 x ξ) (P : MvPolynomial σ K) :
    aeval ξ P = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), aeval (x m) P = 0 := by
  have := h _ (aux_sym_2832.aux_iff_lem_10.2 ⟨P, rfl⟩)
  simp only [eval_map] at this
  exact this
theorem aux_lem_17946 {σ τ : Type} {x : ℕ → σ → ℂ} {y : ℕ → τ → ℂ} {ξ : σ → ℂ} {η : τ → ℂ}
    (h : AuxNs6773 K 𝒰 (fun m => Sum.elim (x m) (y m)) (Sum.elim ξ η)) (hη : AlgebraicIndependent K η)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), AlgebraicIndependent K (x m) ∧ ∀ i, y m i ∈ K) : AlgebraicIndependent K (Sum.elim ξ η) := by
  have inv : ∀ P, iterToSum K σ τ (sumToIter K σ τ P) = P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => rw [sumToIter_C, iterToSum_C_C]
    | add _ _ a b => simp only [map_add, a, b]
    | mul_X _ i a => rcases i with i | i <;> simp only [map_mul, a, sumToIter_Xl, sumToIter_Xr, iterToSum_X, iterToSum_C_X]
  refine algebraicIndependent_iff.2 fun P hP => Function.LeftInverse.injective inv ?_
  rw [map_zero]
  ext α : 1
  refine algebraicIndependent_iff.1 hη _ ((eventually_filter_iff_of_mvpoly_lem_2 (h.comp Sum.inr) _).2 ?_)
  filter_upwards [(eventually_filter_iff_of_mvpoly_lem_2 h P).1 hP, e] with m u v
  have id : ∀ P : MvPolynomial (σ ⊕ τ) K, aeval (x m) (map (eval fun i => (⟨y m i, v.2 i⟩ : K)) (sumToIter K σ τ P)) =
      aeval (Sum.elim (x m) (y m)) P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => simp [sumToIter_C]
    | add _ _ a b => simp only [map_add, a, b]
    | mul_X _ i a => rcases i with i | i <;> simp [a, sumToIter_Xl, sumToIter_Xr] <;> exact Or.inl rfl
  have z := congrArg (fun P => P.coeff α) (algebraicIndependent_iff.1 v.1 _ ((id P).trans u))
  simp only [coeff_map] at z
  have z' : aeval (fun i => (⟨y m i, v.2 i⟩ : K)) ((sumToIter K σ τ P).coeff α) = 0 := z.trans (by simp)
  have := aeval_algebraMap_apply ℂ (fun i => (⟨y m i, v.2 i⟩ : K)) ((sumToIter K σ τ P).coeff α)
  rw [z', map_zero] at this
  exact this
variable (G : AuxStruct184) (k : aux_sym_6675)
include G
theorem aux_sym_3806 (S : AuxNs576) : AuxStruct322 S.X (aux_sym_4243 S.θ) := (G.f.fld_1818 _ _ _ S.θ S.𝒯 S.model).1
theorem mono {W W' : Set S.A} (h : W ⊆ W') : S.aux_sym_3558 W ≤ S.aux_sym_3558 W' := (G.f.fld_1254 _ _ _ (aux_sym_3806 G S)).2.2.2.1 W W' h
theorem aux_lem_6701 (h : x ∈ S.X) : aux_sym_223 S.X (mvpolyComplexCoeffDef_14 S.θ aux_sym_4014) (S.sp x) :=
  have h := S.spec.sub _ (S.spec.least x h).1.1
  ((G.f.fld_560 _ _ S.X S.θ).1 _ h.1.1).2.1 _ h.2
theorem aux_lem_22222 [i : IsAlgClosed K] (h : x ∈ S.X) : auxDef_14139 S.X (aux_sym_4243 S.θ) (S.aux_decl_322 K x) :=
  ((G.f.fld_1557 _ _ _ S.θ S.𝒯 S.model).2 S.aux_decl_452 K i x h).1
theorem aux_le_lem_968 (h : q ∈ S.X) (h' : x ∈ S.X) (e : x ∈ S.sp q) : S.sd x ≤ S.sd q :=
  mono G ((S.spec.least x h').2 ⟨(S.spec.least q h).1.1, e⟩)
theorem AuxNs6770.ev (h : S.AuxNs6770 K 𝒰 p q) (hp : ∀ m, p m ∈ S.X) : ∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ S.aux_decl_322 K q := by
  obtain ⟨s, s1, s2, aux_sym_7098⟩ := aux_sym_2832.aux_lem_16031 (aux_sym_3806 G S) (T := {f ∈ mvpolyComplexCoeffDef_14 S.θ K | f q = 0})
    fun f hf => aux_sym_2832.aux_sym_10542 _ (Set.subset_univ _) hf.1
  exact ((eventually_all_finite s2).2 fun f hf => (h.2 f (s1 hf).1).1 (s1 hf).2).mono fun m y =>
    ⟨hp m, fun f hf h0 => aux_sym_7098 _ (hp m) y f ⟨hf, h0⟩⟩
include k
theorem aux_eq_lem_6353 [i : IsAlgClosed K] (h : x ∈ S.X) : S.aux_sym_3558 (S.aux_decl_322 K x) = aux_sym_332 K (S.θ x) := by
  have n := S.model.ne x h
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  exact eq_of_forall_le_iff fun r => ((((G.f.fld_1557 _ _ _ S.θ S.𝒯 S.model).2 S.aux_decl_452 K i x h).2 c hc).2 r).trans
    ((k.hRK _ _ K _ _ n n).1 c hc r).symm
theorem aux_le_lem_2991 (h : q ∈ S.X) (e : x ∈ S.aux_decl_322 aux_sym_4014 q) : S.sd x ≤ S.sd q ∧ S.aux_sym_7125 x ≤ S.aux_sym_7125 q :=
  ⟨aux_le_lem_968 G h e.1 (aux_lem_18486 (aux_lem_6701 G h) (S.spec.least q h).1.2 e), aux_sym_2832.le_of_subfield_complex_lem_3 k.hRK (S.model.ne x e.1) e⟩
omit G in
theorem aux_sym_9304 (R : S.AuxNs297 S') (𝒰 : Ultrafilter ℕ) {p' : ℕ → S'.A} (hp : ∀ m, p m ∈ S.X) (hp' : ∀ m, p' m ∈ S'.X)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), R.R (p m) (p' m)) : ∃ q q', S.AuxNs6770 aux_sym_4014 𝒰 p q ∧ S'.AuxNs6770 aux_sym_4014 𝒰 p' q' ∧ R.R q q' ∧
      ∀ n, (∀ᶠ m in (𝒰 : Filter ℕ), n ≤ S.aux_sym_7125 (p m) ∧ S'.aux_sym_7125 (p' m) = 0) → S'.aux_sym_7125 q' + n ≤ S.aux_sym_7125 q ∧ S'.sd q' + n ≤ S.sd q := by
  obtain ⟨c₀, T, hT, ev⟩ := aux_sym_2832.eventually_filter_ne_zero_of_finset_lem S.model 𝒰 hp
  obtain ⟨h_step_49064, T', hT', aux_sym_6025⟩ := aux_sym_2832.eventually_filter_ne_zero_of_finset_lem S'.model 𝒰 hp'
  obtain ⟨ξ, hξ⟩ := (k.aux_sym_4465 _ aux_sym_4014 𝒰 (fun m => Sum.elim (aux_sym_138 S.θ c₀ (p m)) (aux_sym_138 S'.θ h_step_49064 (p' m))) inferInstance).1
  obtain ⟨q, a1, a2, a3⟩ := aux_sym_2832.ne_zero_of_complex_eventually_lem S.model S.aux_decl_452 le_rfl hp hT ev (hξ.comp Sum.inl)
  obtain ⟨q', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_sym_2832.ne_zero_of_complex_eventually_lem S'.model S'.aux_decl_452 le_rfl hp' hT' aux_sym_6025 (hξ.comp Sum.inr)
  obtain rfl : ξ = Sum.elim (aux_sym_138 S.θ c₀ q) (aux_sym_138 S'.θ h_step_49064 q') := by rw [a3, aux_sym_5404]; ext (_ | _) <;> rfl
  obtain ⟨𝓡, r1, r2⟩ := R.cl
  have r : R.R q q' := (r2 q a1 q' aux_sym_8407 _ _ (inv_ne_zero a2) (inv_ne_zero aux_sym_6691)).1 fun f hf => by
    rw [← aux_sym_2832.aux_lem_31831, ← aux_sym_2832.aux_lem_31831]
    refine (hξ f (r1 f hf)).2 ?_
    filter_upwards [e, ev, aux_sym_6025] with m u v v'
    rw [aux_sym_2832.aux_lem_31831, aux_sym_2832.aux_lem_31831]
    exact (r2 _ (hp m) _ (hp' m) _ _ (inv_ne_zero v.1) (inv_ne_zero v'.1)).2 u f hf
  refine ⟨q, q', ⟨a1, ?_⟩, ⟨aux_sym_8407, ?_⟩, r, fun n hn => ?_⟩
  · rintro _ ⟨e, P, h1, h2, rfl⟩
    simpa using aux_sym_2832.eventually_filter_iff_of_mvpoly_lem_3 (hξ.comp Sum.inl) a2 h1 h2 id (t := fun _ => 1) fun _ => aux_sym_4014.one_mem
  · rintro _ ⟨e, P, h1, h2, rfl⟩
    simpa using aux_sym_2832.eventually_filter_iff_of_mvpoly_lem_3 (hξ.comp Sum.inr) aux_sym_6691 h1 h2 id (t := fun _ => 1) fun _ => aux_sym_4014.one_mem
  have n1 := S.model.ne q a1
  have aux_sym_6544 := S'.model.ne q' aux_sym_8407
  obtain ⟨-, -, al, -, aux_sym_9054⟩ := R.mem q q' r
  obtain ⟨j, -, hj⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰)
    (P := fun (j : Fin n → S.κ) m => AlgebraicIndependent aux_sym_4014 fun i => aux_sym_138 S.θ c₀ (p m) (j i)) Set.finite_univ).1 (by
      filter_upwards [hn, ev] with m u v
      have z := S.model.ne _ (hp m)
      exact (((k.hRK _ _ aux_sym_4014 _ _ z z).1 c₀ v.1 n).1 u.1).imp fun _ h => ⟨trivial, h⟩)
  obtain ⟨j', hj'⟩ := ((k.hRK _ _ aux_sym_4014 _ _ aux_sym_6544 aux_sym_6544).1 h_step_49064 aux_sym_6691 _).1 le_rfl
  have aux_sym_4725 := aux_lem_17946 (x := fun m i => aux_sym_138 S.θ c₀ (p m) (j i)) (y := fun m i => aux_sym_138 S'.θ h_step_49064 (p' m) (j' i))
    (ξ := fun i => aux_sym_138 S.θ c₀ q (j i)) (by
      have e : ∀ (u : S.κ → ℂ) (v : S'.κ → ℂ), (fun i => Sum.elim u v (Sum.map j j' i)) =
        Sum.elim (fun i => u (j i)) fun i => v (j' i) := fun u v => by ext (_ | _) <;> rfl
      have := hξ.comp (Sum.map j j')
      rw [e, funext fun m => e (aux_sym_138 S.θ c₀ (p m)) (aux_sym_138 S'.θ h_step_49064 (p' m))] at this
      exact this) hj'
    (by filter_upwards [hn, hj] with m u v
        exact ⟨v, fun i => (aux_sym_2832.iff_of_subfield_complex_lem_3 k.hRK (S'.model.ne _ (hp' m))).1 u.2 _ _⟩)
  generalize hz : Sum.elim (fun i => aux_sym_138 S.θ c₀ q (j i)) (fun i => S'.θ q' (j' i) / S'.θ q' h_step_49064) = z at aux_sym_4725
  have z0 : (fun o : Option _ => o.elim 1 z) ≠ 0 := fun h => one_ne_zero (congrFun h none)
  have aux_sym_3384 : ∀ o : Option _, IsAlgebraic (aux_sym_4696 aux_sym_4014 (S.θ q)) (o.elim 1 z) := by
    rintro (_ | i | i) <;> rw [← hz]
    · exact isAlgebraic_one
    · exact isAlgebraic_algebraMap (⟨_, le_sup_right (a := aux_sym_4014) (Subfield.subset_closure ⟨c₀, j i, rfl⟩)⟩ : aux_sym_4696 aux_sym_4014 (S.θ q))
    · exact al _ _
  have l1 := aux_sym_2832.aux_le_lem_6591 k.hRK n1 z0 fun c c' => by rw [div_eq_mul_inv]; exact (aux_sym_3384 c').mul (aux_sym_3384 c).inv
  have aux_sym_1247 := ((k.hRK _ _ aux_sym_4014 _ _ z0 z0).1 none one_ne_zero _).2 ⟨some ∘ finSumFinEquiv.symm, by
    simpa [Function.comp_def] using aux_sym_4725.comp _ finSumFinEquiv.symm.injective⟩
  obtain ⟨-, u1, aux_sym_8753, -⟩ := k.hRK _ _ aux_sym_4014 _ _ n1 aux_sym_6544
  have aux_sym_10939 := aux_sym_8753.1 al
  unfold aux_sym_7125; omega
end AuxNs576
open AuxNs576

theorem aux_sym_216 (G : AuxStruct184) (k : aux_sym_6675) : auxDef_11668 := by
  intro ι S h
  suffices main : ∀ s a (𝒰 : Ultrafilter ℕ) (p : ℕ → (S a).A) q, (S a).sd q < s → (∀ m, p m ∈ (S a).X) → (S a).AuxNs6770 aux_sym_4014 𝒰 p q →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q + (S a).aux_sym_7125 (p m) ≤ (S a).sd (p m) + (S a).aux_sym_7125 q from
    fun a 𝒰 p q => main _ a 𝒰 p q (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ s ih =>
  have aux_sym_3199 := fun a => (G.f.fld_1557 _ _ _ (S a).θ (S a).𝒯 (S a).model).1
  have aux_sym_7320 := fun a => (G.f.fld_2746 _ _ _ (S a).θ (S a).𝒯 _ _ _ _ (S a).model (S a).spec).2.2
  have gen : ∀ a W, auxDef_14139 (S a).X (aux_sym_4243 (S a).θ) W → W ⊆ (S a).X → ∃ w ∈ W, W ⊆ (S a).aux_decl_322 aux_sym_4014 w ∧ (S a).aux_sym_3558 W ≤ (S a).aux_sym_7125 w :=
    fun a W aux_sym_3055 aux_sym_2416 => (aux_sym_3199 a W aux_sym_4014 aux_sym_3055 aux_sym_2832.complex_lem_71).imp fun w u => ⟨u.1, u.2, (mono G u.2).trans (aux_eq_lem_6353 G k (aux_sym_2416 u.1)).le⟩
  have pos : ∀ a (𝒰 : Ultrafilter ℕ) (p : ℕ → (S a).A) q, (S a).sd q < s + 1 → (∀ m, p m ∈ (S a).X) → (S a).AuxNs6770 aux_sym_4014 𝒰 p q →
      (∀ᶠ m in (𝒰 : Filter ℕ), 0 < (S a).aux_sym_7125 (p m)) →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q + (S a).aux_sym_7125 (p m) ≤ (S a).sd (p m) + (S a).aux_sym_7125 q := by
    intro a 𝒰 p q hs hp lim ev
    obtain ⟨n, b, R, hR⟩ := (h a).1 _ (aux_lem_14958 _ _ _ q) (aux_lem_22222 G lim.1)
    obtain ⟨⟨i, e⟩, -, hi⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun (i : Fin n × ℕ) m =>
      ∃ x : (S a).A × (S (b i.1)).A, (x.1 ∈ (S a).aux_decl_322 aux_sym_4014 q ∧ (R i.1).R x.1 x.2 ∧ 0 < i.2 ∧ i.2 ≤ (S a).aux_sym_7125 x.1 ∧ (S (b i.1)).aux_sym_7125 x.2 = 0) ∧
        (R i.1).R (p m) x.2 ∧ (S (b i.1)).sd x.2 + (R i.1).lam + (S a).aux_sym_7125 (p m) ≤ (S a).sd (p m) + i.2)
      (Set.finite_univ.prod (Set.finite_Iic ((S a).aux_sym_3558 ((S a).aux_decl_322 aux_sym_4014 q))))).1 (by
        filter_upwards [ev, lim.ev G hp] with m u v
        obtain ⟨i, p', W, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648, h_step_39768, aux_sym_2875, aux_sym_4409⟩ := hR _ v u
        obtain ⟨w, x1, -, aux_sym_9368⟩ := gen a W aux_sym_3055 fun _ y => (aux_sym_9490 y).1
        exact ⟨(i, _), ⟨trivial, mono G aux_sym_9490⟩, (w, p'), ⟨aux_sym_9490 x1, aux_sym_4648 w x1, aux_sym_2875, aux_sym_9368, h_step_39768⟩, aux_sym_4648 _ aux_sym_2416, aux_sym_4409⟩)
    obtain ⟨x, x1, aux_sym_9368⟩ := eventually_filter_exists_lem_3 hi
    have hp' := fun m => ((R i).mem _ _ (x1 m).2.1).2.1
    obtain ⟨q₁, q', l1, aux_sym_1247, r1, -⟩ := aux_sym_9304 k (R i) 𝒰 hp hp' (aux_sym_9368.mono fun _ y => y.1)
    obtain ⟨ω, q'', aux_sym_2187, aux_sym_3490, -, r2⟩ := aux_sym_9304 k (R i) 𝒰 (fun m => (x1 m).1.1) hp' (Eventually.of_forall fun m => (x1 m).2.1)
    have aux_sym_2778 := r2 e (Eventually.of_forall fun m => (x1 m).2.2.2)
    have y2 := aux_le_lem_2991 G k lim.1 (aux_sym_2187.aux_sym_208 (aux_lem_14958 _ _ _ q) (Eventually.of_forall fun m => (x1 m).1))
    have h_step_28263 := aux_le_lem_2991 G k l1.1 (l1.aux_decl_322 lim)
    have aux_sym_9215 := aux_le_lem_2991 G k aux_sym_3490.1 (aux_sym_3490.aux_decl_322 aux_sym_1247)
    have h_step_20990 := ((R i).mem _ _ r1).2.2.2.1
    have h_step_31393 : 0 < e := (x1 0).2.2.1
    filter_upwards [ih _ 𝒰 _ q'' (by omega) hp' aux_sym_3490, aux_sym_9368] with m u v
    have : (S (b i)).sd (x m).2 + (R i).lam + (S a).aux_sym_7125 (p m) ≤ (S a).sd (p m) + e := v.2
    omega
  intro a 𝒰 p q hs hp lim
  rcases 𝒰.em fun m => 0 < (S a).aux_sym_7125 (p m) with h0 | h0
  · exact pos a 𝒰 p q hs hp lim h0
  obtain ⟨J, b, R, AuxStruct77, n, N, ⟨j₀, h₀⟩, aux_sym_5952⟩ := (h a).2
  suffices zero : ∀ t j, N < n j + t → ∀ (p : ℕ → (S a).A) q, (S a).sd q < s + 1 → (∀ m, p m ∈ (S a).X) → (S a).AuxNs6770 aux_sym_4014 𝒰 p q →
      (∀ᶠ m in (𝒰 : Filter ℕ), (S a).aux_sym_7125 (p m) = 0 ∧ ∃ p', AuxStruct77 j (p m) p') →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q ≤ (S a).sd (p m) + (S a).aux_sym_7125 q by
    filter_upwards [h0, zero (N + 1) j₀ (by omega) p q hs hp lim (h0.mono fun m u => ⟨by omega, h₀ _ (hp m)⟩)] with m u v
    omega
  intro t
  induction t with
  | zero => exact fun j u => absurd (aux_sym_5952 j).1 (by omega)
  | succ t h_step_19079 =>
  intro j hj p q hs hp lim ev
  obtain ⟨-, g1, ⟨ζ, aux_sym_7014, g2⟩, aux_sym_8244⟩ := aux_sym_5952 j
  obtain ⟨p', hp', e1⟩ := eventually_filter_exists_lem_3 (P := fun x => x ∈ (S (b j)).X) (Q := fun m x => AuxStruct77 j (p m) x ∧ (S (b j)).aux_sym_7125 x = 0)
    (ev.mono fun m ⟨u, x, v⟩ => by
      obtain ⟨a1, a2, a3, -⟩ := (R j).mem _ _ (g1 _ _ v).1
      exact ⟨x, a2, v, Nat.le_zero.1 ((aux_sym_2832.aux_le_lem_6591 k.hRK ((S a).model.ne _ a1) ((S _).model.ne _ a2) a3).trans u.le)⟩)
  obtain ⟨q₁, q', l1, aux_sym_1247, r1, r2⟩ := aux_sym_9304 k (R j) 𝒰 hp hp' (e1.mono fun _ y => (g1 _ _ y.1).1)
  have aux_sym_2778 := r2 0 (e1.mono fun _ y => ⟨Nat.zero_le _, y.2⟩)
  have y2 := aux_le_lem_2991 G k l1.1 (l1.aux_decl_322 lim)
  have h_step_28263 := aux_le_lem_2991 G k lim.1 (lim.aux_decl_322 l1)
  have h_step_20990 := ((R j).mem _ _ r1).2.2.2.1
  have fin : (∀ᶠ m in (𝒰 : Filter ℕ), (S (b j)).sd q' ≤ (S (b j)).sd (p' m) + (S (b j)).aux_sym_7125 q') →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q ≤ (S a).sd (p m) + (S a).aux_sym_7125 q := fun u => by
    filter_upwards [u, e1] with m u v
    have := (g1 _ _ v.1).2
    omega
  have hl := aux_sym_1247.ev G hp'
  rcases 𝒰.em fun m => AuxNs156 (S (b j)).X (S (b j)).θ (S (b j)).sp ((S (b j)).aux_decl_322 aux_sym_4014 q') (p' m) with ju | ju
  · obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := eventually_filter_exists_lem_3 (P := fun x => x ∈ (S (b j)).aux_decl_322 aux_sym_4014 q' ∧ 0 < (S (b j)).aux_sym_7125 x)
      (Q := fun m x => p' m ∈ (S (b j)).aux_decl_322 aux_sym_4014 x ∧ (S (b j)).sd x ≤ (S (b j)).sd (p' m) + (S (b j)).aux_sym_7125 x)
      (ju.mono fun m ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648, h_step_39768⟩ => by
        obtain ⟨w, x1, aux_sym_9368, aux_sym_9616⟩ := gen _ W aux_sym_3055 fun _ y => (aux_sym_9490 y).1
        exact ⟨w, ⟨aux_sym_9490 x1, lt_of_lt_of_le aux_sym_4648 aux_sym_9616⟩, aux_sym_9368 aux_sym_2416, (h_step_39768 w x1).trans (Nat.add_le_add_left aux_sym_9616 _)⟩)
    refine fin ?_
    filter_upwards [aux_sym_2416, pos _ 𝒰 w q' (by omega) (fun m => (aux_sym_3055 m).1.1) ⟨aux_sym_1247.1, fun f hf =>
      ⟨fun x => Eventually.of_forall fun m => (aux_sym_3055 m).1.2 f hf x, fun x => (aux_sym_1247.2 f hf).2 ((x.and aux_sym_2416).mono fun _ y => y.2.1.2 f hf y.1)⟩⟩
      (Eventually.of_forall fun m => (aux_sym_3055 m).2)] with m u v
    omega
  obtain ⟨t₁, t1, t2, aux_sym_9222⟩ := aux_sym_2832.complex_subset_lem_6 (aux_sym_3806 G (S a)) (aux_lem_14958 _ _ aux_sym_4014 q) aux_sym_4014.zero_mem
  obtain ⟨t₂, aux_sym_8421, aux_sym_9739, aux_sym_7625⟩ := aux_sym_2832.complex_subset_lem_6 (aux_sym_3806 G (S (b j))) (aux_lem_14958 _ _ aux_sym_4014 q') aux_sym_4014.zero_mem
  obtain ⟨E, aux_sym_10280, E2, aux_sym_2639⟩ := aux_sym_2832.subfield_complex_le_lem ((((t1.union aux_sym_8421).insert ζ).insert (S a).ζ).insert (S (b j)).ζ)
    (Set.insert_subset (aux_sym_2832.iff_of_complex_lem_70.2 (S _).alg) (Set.insert_subset (aux_sym_2832.iff_of_complex_lem_70.2 (S a).alg)
      (Set.insert_subset (aux_sym_2832.iff_of_complex_lem_70.2 aux_sym_7014) (Set.union_subset t2 aux_sym_9739))))
  simp only [Set.insert_subset_iff, Set.union_subset_iff] at E2
  obtain ⟨aux_sym_619, aux_sym_2634, aux_sym_6603, h_step_14060, h_step_36088⟩ := E2
  have aux_sym_3048 := of_complex_lem_416 h_step_14060 aux_sym_9222
  have h_step_4368 := of_complex_lem_416 h_step_36088 aux_sym_7625
  obtain ⟨c, e, hA⟩ := (S (b j)).arith E _ aux_sym_10280 h_step_4368
  rcases 𝒰.em fun m => ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → ∀ x, AuxNs39 (S (b j)).X (S (b j)).θ σ (p' m) x →
    ∀ d, AuxNs823 E d ((S (b j)).θ x) → (S (b j)).AuxStruct232 ((S (b j)).sp x) (c * d ^ e) with hx | hx
  · have f := k.fld_952 _ _ _ _ _ _ _ _ _ (S (b j)).model (S _).spec (S _).orbit E (aux_sym_2832.complex_lem_71.mono aux_sym_2639).to_subtype aux_sym_619 _ h_step_4368 c e
    obtain ⟨Z, -, aux_sym_5944⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun Z m => Z = (S (b j)).sp (p' m)) f).1 (by
      filter_upwards [hl, e1, ju, hx] with m x1 aux_sym_9368 aux_sym_9616 aux_sym_647
      exact ⟨_, ⟨p' m, x1, fun c₀ i => aux_sym_2832.of_subfield_complex_lem_7 E ((aux_sym_2832.iff_of_subfield_complex_lem_3 k.hRK ((S _).model.ne _ (hp' m))).1 aux_sym_9368.2 c₀ i), aux_sym_9616, rfl, aux_sym_647⟩, rfl⟩)
    refine fin (aux_sym_5944.mono fun m u => (aux_le_lem_968 G (hp' m) aux_sym_1247.1 (aux_sym_1247.aux_sym_208 (aux_lem_6701 G (hp' m)) (aux_sym_5944.mono fun m' v => ?_))).trans (Nat.le_add_right _ _))
    rw [← u, v]; exact ((S _).spec.least _ (hp' m')).1.2
  obtain ⟨F, hF⟩ := aux_sym_8244 c
  obtain ⟨j', -, aux_sym_2598⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun j' m => ∃ x,
    (x ∈ (S a).aux_decl_322 aux_sym_4014 q ∧ n j < n j' ∧ (S a).aux_sym_7125 x = 0 ∧ ∃ x', AuxStruct77 j' x x') ∧ (S a).aux_decl_322 E x = (S a).aux_decl_322 E (p m) ∧ (S a).sd x = (S a).sd (p m))
    F.finite_toSet).1 (by
      filter_upwards [hl, e1, ju, hx, ev, lim.ev G hp] with m x1 aux_sym_9368 aux_sym_9616 aux_sym_647 aux_sym_3929 aux_sym_3541
      simp only [not_forall] at aux_sym_647
      obtain ⟨σ, hσ, y, c1, d, hd, aux_sym_6833⟩ := aux_sym_647
      obtain ⟨aux_sym_6133, aux_sym_7310⟩ := ((((aux_sym_7320 _ σ (hσ _ aux_sym_619)).2 _ _ c1).2 E hσ).2 _ h_step_4368)
      obtain ⟨σ', y', hσ', c2, id⟩ := (hA d y (aux_sym_6133.1 x1) hd fun j => aux_sym_9616 (aux_sym_7310 j)).resolve_left aux_sym_6833
      obtain ⟨x, aux_sym_10146, -⟩ := (S a).spec.aux_sym_7594 σ (hσ _ aux_sym_2634) _ (hp m)
      obtain ⟨x', aux_sym_10046, -⟩ := (S a).spec.aux_sym_7594 σ' (hσ' _ aux_sym_2634) _ aux_sym_10146.2.1
      obtain ⟨j', m1, aux_sym_1112, aux_sym_9946⟩ := hF _ _ (g2 σ' (hσ' _ aux_sym_6603) _ _ _ _ (g2 σ (hσ _ aux_sym_6603) _ _ _ _ aux_sym_9368.1 aux_sym_10146 c1) aux_sym_10046 c2) id
      obtain ⟨f1, f2⟩ := (aux_sym_7320 _ σ (hσ _ aux_sym_2634)).2 _ _ aux_sym_10146
      obtain ⟨aux_sym_2616, aux_sym_9157⟩ := (aux_sym_7320 _ σ' (hσ' _ aux_sym_2634)).2 _ _ aux_sym_10046
      exact ⟨j', m1, x', ⟨((aux_sym_9157 E hσ').2 _ aux_sym_3048).1.1 (((f2 E hσ).2 _ aux_sym_3048).1.1 aux_sym_3541), aux_sym_1112,
        (aux_sym_2832.iff_of_subfield_complex_lem_3 k.hRK ((S a).model.ne _ aux_sym_10046.2.1)).2 (aux_sym_2832.mem_of_ring_hom_complex_lem_3 aux_sym_10046 (aux_sym_2832.mem_of_ring_hom_complex_lem_3 aux_sym_10146
          ((aux_sym_2832.iff_of_subfield_complex_lem_3 k.hRK ((S a).model.ne _ (hp m))).1 aux_sym_3929.1))), aux_sym_9946⟩, (aux_sym_9157 E hσ').1.trans (f2 E hσ).1, aux_sym_2616.trans f1⟩)
  obtain ⟨x, x1, aux_sym_9368⟩ := eventually_filter_exists_lem_3 aux_sym_2598
  choose x' hx' using fun m => (x1 m).2.2.2
  have aux_sym_5889 := fun m => ((aux_sym_5952 j').2.1 _ _ (hx' m)).1
  obtain ⟨q₂, -, aux_sym_2187, -⟩ := aux_sym_9304 k (R j') 𝒰 (fun m => (x1 m).1.1) (fun m => ((R j').mem _ _ (aux_sym_5889 m)).2.1) (Eventually.of_forall aux_sym_5889)
  have m1 := aux_sym_2187.aux_sym_208 (aux_lem_14958 _ _ _ q) (Eventually.of_forall fun m => (x1 m).1)
  have aux_sym_1112 : q ∈ (S a).aux_decl_322 E q₂ := ⟨lim.1, fun f hf u => (lim.2 f (aux_sym_2832.aux_sym_10542 _ aux_sym_2639 hf)).2 (by
    filter_upwards [(aux_sym_2187.2 f (aux_sym_2832.aux_sym_10542 _ aux_sym_2639 hf)).1 u, aux_sym_9368] with m v w
    exact (w.1.ge (mem_of_complex_lem_189 _ _ (hp m))).2 f hf v)⟩
  have aux_sym_3392 : ∀ y ∈ (S a).X, (S a).aux_sym_7125 y = aux_sym_332 E ((S a).θ y) := fun y u =>
    ((k.hRK _ _ E _ _ ((S a).model.ne y u) ((S a).model.ne y u)).2.2.2 aux_sym_4014 aux_sym_2639).2 fun _ => aux_sym_2832.of_subfield_complex_lem_7 E
  have aux_sym_9946 := aux_sym_2832.le_of_subfield_complex_lem_3 k.hRK ((S a).model.ne q lim.1) aux_sym_1112
  rw [← aux_sym_3392 _ lim.1, ← aux_sym_3392 _ aux_sym_2187.1] at aux_sym_9946
  have aux_sym_3185 : (S a).aux_decl_322 aux_sym_4014 q₂ = (S a).aux_decl_322 aux_sym_4014 q := by_contra fun ne => by
    have := ((G.f.fld_1254 _ _ _ (aux_sym_3806 G (S a))).2.2.2.2 _ (aux_lem_22222 G aux_sym_2187.1)).2 _ (aux_lem_22222 G lim.1)
      ((aux_lem_18486 (aux_lem_14958 _ _ _ q) m1).ssubset_of_ne ne)
    exact absurd (((aux_eq_lem_6353 G k lim.1).le.trans aux_sym_9946).trans (aux_eq_lem_6353 G k aux_sym_2187.1).ge) (not_le.2 this)
  have h_step_31393 := aux_le_lem_2991 G k lim.1 m1
  have h_step_34923 := aux_le_lem_2991 G k aux_sym_2187.1 (aux_sym_3185.ge (mem_of_complex_lem_189 _ _ lim.1))
  have h_step_15348 := (x1 0).2.1
  filter_upwards [h_step_19079 j' (by omega) x q₂ (by omega) (fun m => (x1 m).1.1) aux_sym_2187
    (Eventually.of_forall fun m => (x1 m).2.2), aux_sym_9368] with m u v
  omega

theorem aux_sym_3374 (G : AuxStruct184) (k : aux_sym_6675) : auxDef_2580 := by
  intro ι S a co em V hV
  by_contra hinf
  obtain ⟨s, aux_sym_6151⟩ := ((G.f.fld_560 _ _ (S a).X (S a).θ).1 V hV.1).1
  obtain ⟨n, κ, K, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_7150⟩ := aux_sym_2832.subfield_complex_mem_of_finset_lem_2 s
  have aux_sym_3048 : aux_sym_223 (S a).X (mvpolyComplexCoeffDef_14 (S a).θ K) V := of_complex_lem_416 (Subfield.closure_le.2 aux_sym_7150) aux_sym_6151
  have VX : V ⊆ (S a).X := by obtain ⟨T, -, rfl⟩ := aux_sym_3048; exact fun _ h => h.1
  have aux_sym_3724 := fun x u => ((G.f.fld_2746 _ _ _ (S a).θ (S a).𝒯 _ _ _ _ (S a).model (S a).spec).2.1 K aux_sym_5555 x u).2
  let W := Set.Infinite.natEmbedding _ hinf
  have opt : ∀ m, ∀ T ∈ V, (W m).1 ⊆ (S a).aux_decl_322 K T → ((S a).sd T : ℤ) - aux_sym_332 K ((S a).θ T) ≤ aux_sym_3781 _ _ (S a).aux_sym_1043 (W m).1 →
      (W m).1 = (S a).aux_decl_322 K T := fun m T hT h1 h2 => by_contra fun ne => by
    have := (W m).2.2.2 _ (aux_lem_22222 G (VX hT)) (h1.ssubset_of_ne ne) (aux_lem_18486 aux_sym_3048 hT)
    rw [aux_sym_3724 T (VX hT) _ (mem_of_complex_lem_189 _ _ (VX hT)) subset_rfl] at this
    rw [← aux_eq_lem_6353 G k (VX hT)] at h2
    exact absurd this (not_lt.2 h2)
  choose p p1 p2 using fun m => (G.f.fld_1557 _ _ _ (S a).θ (S a).𝒯 (S a).model).1 (W m).1 K (W m).2.1 (Set.countable_coe_iff.1 aux_sym_3657)
  have aux_sym_1632 : ∀ m, p m ∈ V := fun m => (W m).2.2.1 (p1 m)
  have hp := fun m => VX (aux_sym_1632 m)
  have lo : ∀ m, ((S a).sd (p m) : ℤ) - aux_sym_332 K ((S a).θ (p m)) ≤ aux_sym_3781 _ _ (S a).aux_sym_1043 (W m).1 := fun m => by
    have e2 : (S a).aux_sym_3558 (W m).1 ≤ _ := (mono G (p2 m)).trans (aux_eq_lem_6353 G k (hp m)).le
    rw [aux_sym_3724 _ (hp m) _ (p1 m) (p2 m)]
    exact sub_le_sub_left (by exact_mod_cast e2) _
  obtain ⟨b, e, e1, e2⟩ := em n κ K aux_sym_5336 aux_sym_5555 aux_sym_9236 aux_sym_4183
  obtain ⟨q, lim, aux_sym_1247⟩ := e2 (hyperfilter ℕ) p hp
  obtain ⟨i, hi⟩ := (e1 q lim.1).2
  have fin : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (W m).1 = (S a).aux_decl_322 K q := by
    filter_upwards [co b _ _ _ (fun m => ((e1 _ (hp m)).1 i).1) (aux_sym_1247 i), lim.ev G hp] with m x y
    refine opt m q (lim.aux_sym_208 aux_sym_3048 (Eventually.of_forall aux_sym_1632)) ((p2 m).trans (aux_lem_18486 (aux_lem_14958 _ _ _ _) y)) (le_trans ?_ (lo m))
    obtain ⟨-, aux_sym_2778, -⟩ := (e1 q lim.1).1 i
    obtain ⟨-, y2, h_step_28263⟩ := (e1 _ (hp m)).1 i
    omega
  refine Set.Finite.notMem_hyperfilter (Set.Subsingleton.finite fun m hm m' hm' => ?_) fin
  exact W.injective (Subtype.ext (hm.trans hm'.symm))
end AuxNs1671
