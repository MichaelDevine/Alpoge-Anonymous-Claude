import Proofs.MvPolynomial.MvpolyPolyPowerSeriesDefs3

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.AuxNs3605.G
open Polynomial Filter
open AuxNs2111 (aux_sym_5908 aux_sym_6963 AuxNs4853 aux_sym_10408)

def aux_sym_378 {ι A : Type} [Fintype ι] [CommRing A] (v : ι → A) : MvPolynomial ι A := ∑ a, .monomial (.single a 1) (v a)
theorem aux_eq_lem_11487 {ι A B : Type} [Fintype ι] [CommRing A] [CommRing B] (f : A →+* B) (v : ι → A) :
    MvPolynomial.map f (aux_sym_378 v) = aux_sym_378 (f ∘ v) := by simp [aux_sym_378]
theorem aux_eq_lem_11430 {ι A : Type} [Fintype ι] [CommRing A] (v : ι → A) (a : ι) : (aux_sym_378 v).coeff (.single a 1) = v a := by
  classical simp [aux_sym_378, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finsupp.single_left_inj]
theorem conj {R O : Subring ℂ} (alg : ∀ a : ℂ, IsAlgebraic R a) {G : Subgroup aux_sym_5908} (fx : ∀ σ ∈ G, ∀ r ∈ R, σ r = r)
    (st : ∀ σ ∈ G, ∀ a ∈ O, σ a ∈ O) (cl : ∀ τ : aux_sym_5908, (∀ F : Finset ℂ, ∃ σ ∈ G, ∀ a ∈ F, σ a = τ a) → τ ∈ G) {Ω : Type} [CommRing Ω]
    [IsDomain Ω] (s s' : O →+* Ω) (h : ∀ a : O, (∀ σ ∈ G, σ a = a) → s a = s' a) :
    ∃ σ ∈ G, ∀ a a' : O, σ a = a' → s a' = s' a := by
  classical
  have fin : ∀ a : ℂ, (Set.range fun σ : G => σ.1 a).Finite := fun a => (alg a).elim fun P k => (P.rootSet_finite ℂ).subset
    (Set.range_subset_iff.2 fun σ => mem_rootSet.2 ⟨k.1, (aeval_algHom_apply (⟨σ.1.toRingHom, fun r => fx σ σ.2 r r.2⟩ : ℂ →ₐ[R] ℂ)
      a P).trans (by rw [k.2, map_zero])⟩)
  obtain ⟨r, hr⟩ : ∃ r : G → O →+* O, ∀ σ a, (r σ a : ℂ) = σ.1 a := ⟨fun σ => σ.1.toRingHom.restrict O O (st σ σ.2), fun _ _ => rfl⟩
  have : ∀ F : Finset O, ∃ σ : G, ∀ a ∈ F, s (r σ a) = s' a := fun F => by
    obtain ⟨T, hT⟩ := ((Set.Finite.pi' fun a : F => (fin a).preimage (Subtype.val_injective (p := (· ∈ O))).injOn).subset
      (Set.range_subset_iff.2 fun σ a => ⟨σ, (hr σ a).symm⟩)).exists_finset
    have m : ∀ σ, ∀ v ∈ T, r σ ∘ v ∈ T := fun σ v m => ((hT v).1 m).elim fun τ e => (hT _).2 ⟨σ * τ, funext fun a =>
      Subtype.ext (by rw [← e, Function.comp, hr, hr, hr]; rfl)⟩
    have k : ∀ {B : Type} [CommRing B] (f : O →+* B), (∏ v ∈ T, (X - C (aux_sym_378 v))).map (MvPolynomial.map f) =
        ∏ v ∈ T, (X - C (aux_sym_378 (f ∘ v))) := fun f => by simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, aux_eq_lem_11487]
    have e := (k s).symm.trans (.trans (Polynomial.ext fun i => MvPolynomial.ext _ _ fun μ => by
      simp only [coeff_map, MvPolynomial.coeff_map]
      refine h _ fun σ g => (hr ⟨σ, g⟩ _).symm.trans (congrArg _ ?_)
      rw [← MvPolynomial.coeff_map, ← coeff_map, k, Finset.prod_nbij' (r ⟨σ, g⟩ ∘ ·) (r ⟨σ, g⟩⁻¹ ∘ ·) (m _) (m _)
        (fun v _ => funext fun a => Subtype.ext (by rw [Function.comp, Function.comp, hr, hr]; exact σ.symm_apply_apply _))
        (fun v _ => funext fun a => Subtype.ext (by rw [Function.comp, Function.comp, hr, hr]; exact σ.apply_symm_apply _))
        (g := fun v => X - C (aux_sym_378 v)) fun _ _ => rfl]) (k s'))
    replace e := congrArg (eval (aux_sym_378 (s' ∘ Subtype.val))) e
    simp only [eval_prod, eval_sub, eval_X, eval_C] at e
    obtain ⟨v, m, z⟩ := Finset.prod_eq_zero_iff.1 (e.trans (Finset.prod_eq_zero ((hT Subtype.val).2
      ⟨1, funext fun a => Subtype.ext (hr 1 a)⟩) (sub_self _)))
    obtain ⟨σ, rfl⟩ := (hT v).1 m
    exact ⟨σ, fun a u => by simpa only [aux_eq_lem_11430] using! congrArg (·.coeff (.single ⟨a, u⟩ 1)) (sub_eq_zero.1 z).symm⟩
  choose σ hσ using this
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter (Finset O))
  choose t _ ht using fun a => (U.eventually_exists_mem_iff (P := fun b F => (σ F).1 a = b) (fin a)).1
    (.of_forall fun F => ⟨_, ⟨σ F, rfl⟩, rfl⟩)
  have aux_sym_1952 : ∀ {a b}, (∀ᶠ F in U, (σ F).1 a = b) → t a = b := fun k => ((ht _).and k).exists.elim fun _ e => e.1.symm.trans e.2
  let τ : ℂ →ₐ[R] ℂ := ⟨⟨⟨⟨t, aux_sym_1952 (.of_forall fun _ => map_one _)⟩, fun a b => aux_sym_1952 (((ht a).and (ht b)).mono fun _ e => by
    rw [map_mul, e.1, e.2])⟩, aux_sym_1952 (.of_forall fun _ => map_zero _), fun a b => aux_sym_1952 (((ht a).and (ht b)).mono fun _ e => by
      rw [map_add, e.1, e.2])⟩, fun c => aux_sym_1952 (.of_forall fun F => fx _ (σ F).2 c c.2)⟩
  have : Algebra.IsAlgebraic R ℂ := ⟨alg⟩
  exact ⟨.ofBijective τ.toRingHom (Algebra.IsAlgebraic.algHom_bijective τ), cl _ fun F => ((eventually_all_finset F).2 fun a _ =>
    ht a).exists.elim fun K e => ⟨_, (σ K).2, e⟩, fun a a' e => ((ht a).and ((eventually_ge_atTop {a}).filter_mono hU)).exists.elim
      fun F k => (congrArg s (Subtype.ext ((hr _ _).trans (k.1.trans e)))).symm.trans (hσ F a (k.2 (Finset.mem_singleton_self a)))⟩
variable {p : ℕ} [Fact p.Prime] {u : aux_sym_10408 p} {e : PowerSeries u.W →+* ℂ} {O : Subring ℂ}
theorem aux_sym_472 (A : AuxNs4853 u e O) {σ : aux_sym_5908} (h : σ ∈ aux_sym_6963 e) : ∀ a ∈ O, σ a ∈ O := fun a m => (A.int _).2
  (((A.int a).1 m).map (⟨σ.toRingHom, fun ⟨_, f, k⟩ => k ▸ h f⟩ : ℂ →ₐ[e.range] ℂ))

theorem aux_sym_7063 : AuxNs3713 := fun p _ u e t O _ A _ s s' h => conj A.alg (G := ⟨⟨⟨aux_sym_5986 u e t, fun {a b} x y => ⟨fun f =>
    (congrArg a (y.1 f)).trans (x.1 f), fun j => (congrArg a (y.2 j)).trans (x.2 j)⟩⟩, fun _ => rfl, fun _ => rfl⟩, fun {a} x =>
      ⟨fun f => a.symm_apply_eq.2 (x.1 f).symm, fun j => a.symm_apply_eq.2 (x.2 j).symm⟩⟩) (fun _ x _ ⟨f, k⟩ => k ▸ x.1 f)
  (fun _ x => aux_sym_472 A x.1) (fun _ k => ⟨fun f => (k {e f}).elim fun _ x => (x.2 _ (Finset.mem_singleton_self _)).symm.trans (x.1.1 f),
    fun j => (k {t j}).elim fun _ x => (x.2 _ (Finset.mem_singleton_self _)).symm.trans (x.1.2 j)⟩) s s' h

end aux_sym_6671.AuxNs3605.G
