import Proofs.IntermediateField.IntermediateFieldDerivationPoly4
import Proofs.General.AuxLemmas1075

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs987.V
open IntermediateField GT aux_sym_10583 Set aux_sym_9017 aux_sym_9017.AuxNs1946
open AuxNs2186.W (aux_sym_2532 aux_sym_5701)
open Fintype (card)
theorem aux_decl_503 {τ : Type} [Fintype τ] (p : ℕ → Set τ → Prop) (h : ∀ i, p i ∅) : ∃ i ≤ card τ, ∃ A, p (i + 1) A ∧ ∀ a ∉ A, ¬ p i (insert a A) := by
  by_contra! q
  have : ∀ j ≤ card τ + 1, ∃ A : Set τ, A.ncard = j ∧ p (card τ + 1 - j) A := fun j l => by
    induction j with
    | zero => exact ⟨∅, ncard_empty _, h _⟩
    | succ j ih =>
      obtain ⟨A, e, a⟩ := ih (by omega)
      obtain ⟨b, n, c⟩ := q (card τ - j) (by omega) A (by rwa [show card τ - j + 1 = card τ + 1 - j by omega])
      exact ⟨_, by rw [ncard_insert_of_notMem n, e], by rwa [Nat.add_sub_add_right]⟩
  obtain ⟨A, e, -⟩ := this _ le_rfl
  have := ncard_le_card A
  rw [Nat.card_eq_fintype_card] at this
  omega
def aux_sym_8270 (C : ℕ → ℕ) (m c N : ℕ) : ℕ := ((C N + 1) * m + m + (c * (C N + 1) + c)) * N
theorem aux_le_lem_7285 (C : ℕ → ℕ) {m : ℕ} (h : 0 < m) (c N : ℕ) : N ≤ aux_sym_8270 C m c N := Nat.le_mul_of_pos_left _ (by omega)
theorem aux_sym_2349 (C : ℕ → ℕ) {m : ℕ} (h : 0 < m) (c N i : ℕ) : N ≤ (aux_sym_8270 C m c)^[i] N := Function.id_le_iterate_of_id_le (aux_le_lem_7285 C h c) i N
theorem aux_sym_4440 {P D V : ℕ → ℕ} (hP : ∀ s, P s ≤ aux_sym_2532 6 (100 ^ 1) s) (hD : ∀ s, D s ≤ aux_sym_2532 6 (100 ^ 1) s) (hV : ∀ s, V s ≤ aux_sym_2532 6 (100 ^ 1) s) {s q d m r i : ℕ} (h : q + d ≤ s) (m0 : 0 < m) (hm : m ≤ 2 ^ 2 ^ (d + 14))
    (hr : r ≤ D (s + m)) (hi : i ≤ q) : (aux_sym_8270 (fun N => V (P (N * N) + P (N * N) * D (P (N * N) + N))) m ((s + q + 1) * m))^[i + 1] (s + m + (s + q + 1) * m + r + 4) * r ≤ aux_sym_2532 6 (100 ^ 3 * (s + 1)) s := by
  have a1 : aux_sym_5701 6 4 s m := hm.trans (aux_sym_5701.pow aux_sym_5701.aux_sym_373 (aux_sym_5701.pow aux_sym_5701.aux_sym_373 (aux_sym_5701.add aux_sym_5701.aux_decl_256 aux_sym_5701.aux_sym_373)))
  have a2 : aux_sym_5701 6 5 s (s + m) := aux_sym_5701.add aux_sym_5701.aux_decl_256 a1
  have a3 : aux_sym_5701 6 107 s (s + m + (s + q + 1) * m + r + 4) := aux_sym_5701.aux_decl_289 (aux_sym_5701.add (aux_sym_5701.add a2 (aux_sym_5701.mul (aux_sym_5701.aux_decl_289 (aux_sym_5701.add aux_sym_5701.aux_decl_256 aux_sym_5701.aux_decl_256)) a1)).mono (hr.trans (aux_sym_5701.aux_sym_387 (hD _) a2)))
  generalize (s + q + 1) * m = c at a3 ⊢
  generalize e : aux_sym_8270 _ m c = f
  have aux_sym_6438 := fun i => e ▸ aux_sym_2349 _ m0 c (s + m + c + r + 4) i
  have aux_sym_6135 := aux_sym_5701.aux_sym_387 (aux_sym_5701.aux_decl_240 (k := 6) (j := 400) (fun i => f^[i] (s + m + c + r + 4)) (fun i => by
    have := aux_sym_6438 i
    rw [Function.iterate_succ_apply']
    generalize f^[i] _ = N at this ⊢
    have aux_sym_8407 : aux_sym_5701 6 101 N (P (N * N)) := aux_sym_5701.aux_sym_387 (hP _) (aux_sym_5701.mul (j := 0) aux_sym_5701.aux_decl_256 aux_sym_5701.aux_decl_256)
    have aux_sym_6691 : aux_sym_5701 6 202 N (D (P (N * N) + N)) := aux_sym_5701.aux_sym_387 (hD _) (aux_sym_5701.add aux_sym_8407 aux_sym_5701.aux_decl_256)
    have aux_sym_5404 : aux_sym_5701 6 305 N (V (P (N * N) + P (N * N) * D (P (N * N) + N)) + 1) := aux_sym_5701.aux_decl_289 (aux_sym_5701.aux_sym_387 (hV _) (aux_sym_5701.add (j := 203) aux_sym_8407.mono (aux_sym_5701.mul aux_sym_8407.mono aux_sym_6691)))
    exact e ▸ (aux_sym_5701.mul (aux_sym_5701.add (aux_sym_5701.add (aux_sym_5701.mul aux_sym_5404 aux_sym_5701.aux_decl_256) aux_sym_5701.aux_decl_256) (aux_sym_5701.add (aux_sym_5701.mul aux_sym_5701.aux_decl_256 aux_sym_5404) aux_sym_5701.aux_decl_256)) aux_sym_5701.aux_decl_256).mono) (i + 1)) a3
  exact (aux_sym_5701.mul aux_sym_6135 (le_trans (by have := aux_sym_6438 (i + 1); omega) aux_sym_6135)).mono (by omega)
section
variable {F B L σ ι : Type} [Field F] [Field B] [Field L] [Algebra F B]
theorem aux_sym_332 {U : Submodule F B} (f : U.FG) {r : ℕ} {ψ : Fin r → B} (li : LinearIndependent F ψ) (h : ∀ i, ψ i ∈ U) : r ≤ Module.finrank F U := by
  have := Module.Finite.iff_fg.2 f
  simpa using (LinearIndependent.of_comp U.subtype (v := fun i => (⟨ψ i, h i⟩ : U)) li).fintype_card_le_finrank
theorem aux_sym_5331 {U : Submodule F B} (h1 : 1 ∈ U) {u : σ → B} (h : ∀ i, u i ∈ U) {p : MvPolynomial σ F} {C : ℕ} (d : p.totalDegree ≤ C) : MvPolynomial.aeval u p ∈ U ^ C := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine sum_mem fun α a => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (pow_le_pow_right' (Submodule.one_le.2 h1) ((MvPolynomial.le_totalDegree a).trans d) ?_)
  rw [Finsupp.sum]
  induction α.support using Finset.cons_induction with
  | empty => simp
  | cons i s n ih => rw [Finset.prod_cons, Finset.sum_cons, pow_add]; exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (h i) _) ih
theorem aux_sym_5049 (α : B →+* L) (O : ValuationSubring L) {a b : B} (h : (O.comap α).valuation a ≤ (O.comap α).valuation b) : O.valuation (α a) ≤ O.valuation (α b) :=
  let ⟨c, e⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 h; (O.valuation_le_iff _ _).2 ⟨⟨α c, c.2⟩, (map_mul α _ _).symm.trans (congrArg α e)⟩
theorem aux_sym_4418 {K' : Type} [Field K'] [Algebra K' L] (β : F →+* K') (α : B →+* L) (h : ∀ a, algebraMap K' L (β a) = α (algebraMap F B a)) {θ : B} :
    (adjoin F {θ} = ⊤ → ∀ x, α x ∈ adjoin K' {α θ}) ∧ ∀ (O : ValuationSubring L) χ, aux_sym_9612 (O.comap α) θ χ → aux_sym_9612 O (α θ) (χ.map β) := by
  have ev : ∀ (p : Polynomial F) (x : B), α (Polynomial.aeval x p) = Polynomial.aeval (α x) (p.map β) := fun p x => Polynomial.map_aeval_eq_aeval_map (RingHom.ext h) p x
  refine ⟨fun e x => (adjoin_le_subfield F {θ} (K := (adjoin K' {α θ}).toSubfield.comap α) (range_subset_iff.2 fun c => ?_) (singleton_subset_iff.2 (mem_adjoin_simple_self _ _))) (e.ge trivial),
    fun O χ ⟨a, b, c, d⟩ => ⟨a.map β, by rw [← ev, b, map_zero], fun n => by rw [Polynomial.coeff_map, h]; exact c n, ?_⟩⟩
  · exact show α _ ∈ adjoin K' {α θ} from h c ▸ IntermediateField.algebraMap_mem _ _
  · rw [Polynomial.derivative_map, ← ev, ← O.valuation.map_one, ← α.map_one]
    exact le_antisymm (aux_sym_5049 α O (d.trans (map_one _).symm).le) (aux_sym_5049 α O (d.trans (map_one _).symm).ge)
variable (F) in
def aux_sym_8534 [Fintype σ] [Fintype ι] (u : σ → B) (b : ι → B) (C : ℕ) : Prop := ∃ (p : MvPolynomial σ F) (θ φ : B) (χ : Polynomial (adjoin F (range u))), MvPolynomial.aeval u p ≠ 0 ∧ p.totalDegree ≤ C ∧
  adjoin (adjoin F (range u)) {θ} = ⊤ ∧ φ ≠ 0 ∧ ∀ O, Over F O → O.valuation φ * ht b O ≤ ht u O ^ C ∧ ((∀ i, u i ∈ O) → O.valuation (MvPolynomial.aeval u p) = 1 → aux_sym_9612 O θ χ)
theorem aux_sym_8178 {Λ P Q : Type} [Algebra F L] [Fintype σ] [DecidableEq σ] [Fintype Λ] [Fintype Q] {D : σ → Derivation F L L} {O : ValuationSubring L} (o : Over F O) {m c C : ℕ}
    (α : Λ ⊕ Fin (c * C + c) → B →ₐ[F] L) (ρ : P → B) (x : Q → L) {f v : Λ ⊕ Fin (c * C + c) → L} (v0 : ∀ l, v l ≠ 0) (h2 : ∀ l, ∃ f' ∈ Submodule.span F (range ρ) ^ C, α l f' = f l * v l)
    {G : L} {h : O.ValueGroup} (g1 : aux_sym_6738 D O m G (h ^ c)) (g2 : ∀ q, aux_sym_6738 D O m (G * x q) (h ^ c)) (aux_sym_8244 : ∀ π : _ → P, aux_sym_6738 D O m (G * ∏ l, α l (ρ (π l))) (h ^ c))
    (hb : ∀ l, h ≤ O.valuation (v (.inr l))) : aux_sym_6738 D O (C * m + m) (G ^ C * (∏ l, f l) * G) (ht x O * ∏ l, O.valuation (v (.inl l)))⁻¹ := by
  obtain ⟨u, hu, u0, aux_sym_538⟩ := aux_ne_zero_lem_662 x O
  have h1 : aux_sym_6738 D O m (G * u) (h ^ c) := by
    rcases hu with e | ⟨π, e⟩
    · rw [e, mul_one]; exact g1
    · rw [← e]; exact g2 π
  choose f' hf' aux_sym_2110 using h2
  have h3 : aux_sym_6738 D O (C * m) (G ^ C * ∏ l, α l (f' l)) ((h ^ c) ^ C) := aux_le_lem_6545 (o := o) le_rfl C (aux_sym_7739 α ρ G (submoduleDef_60 D m (h ^ c) F o) aux_sym_8244 C f' hf')
  have h4 := (h3.mul h1).smul (g' := (u * ∏ l, v l)⁻¹) (γ' := (ht x O * ∏ l, O.valuation (v (.inl l)))⁻¹) (by
    rw [map_inv₀, map_mul, map_prod, aux_sym_538, Fintype.prod_sum_type, ← pow_mul, ← pow_add]
    refine aux_lem_474 ?_ (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero _).2 (v0 _))
    have := Finset.pow_card_le_prod Finset.univ (fun l => O.valuation (v (.inr l))) _ fun l _ => hb l
    rwa [Finset.card_univ, Fintype.card_fin] at this)
  rwa [Finset.prod_congr rfl fun l _ => aux_sym_2110 l, prod_eq_lem_113 _ _ _ u0 v0] at h4
theorem aux_sym_62 [Algebra F L] [Fintype σ] [Fintype ι] {U : Submodule F B} (h1 : 1 ∈ U) {u : σ → B} (h : ∀ i, u i ∈ U) {b : ι → B} {C : ℕ} {f φ : B} (aux_sym_1305 : f ≠ 0) (hf : f ∈ U ^ C) (aux_sym_5027 : φ ≠ 0)
    (α : B →ₐ[F] L) {O : ValuationSubring L} {w : Option σ → L} (e : ∀ a, w a = α (a.elim f⁻¹ u)) {b' : ι → L} (e' : ∀ i, α (b i) = b' i)
    (d : (O.comap (α : B →+* L)).valuation φ * ht b _ ≤ ht u _ ^ C) : (∃ v ≠ 0, (∃ f' ∈ U ^ (C + 1), α f' = α f * v) ∧ O.valuation v = ht w O) ∧
      ∃ v ≠ 0, (∃ f' ∈ U ^ (C + 1), α f' = α φ * v) ∧ ht b' O ≤ O.valuation v := by
  have m : ∀ a ∈ U ^ C, ∀ b ∈ U, a * b ∈ U ^ (C + 1) := fun a p b q => pow_succ U C ▸ Submodule.mul_mem_mul p q
  constructor
  · obtain ⟨v, aux_sym_6589, v0, ev⟩ := aux_ne_zero_lem_662 w O
    refine ⟨v, v0, ?_, ev⟩
    rcases aux_sym_6589 with rfl | ⟨_ | a, rfl⟩
    · exact ⟨_, m _ hf _ h1, by rw [map_mul, map_one]⟩
    · exact ⟨_, Submodule.pow_mem_pow _ h1 _, by rw [e, ← map_mul, one_pow]; exact congrArg α (mul_inv_cancel₀ aux_sym_1305).symm⟩
    · exact ⟨_, m _ hf _ (h a), by rw [map_mul, e]; rfl⟩
  · obtain ⟨v, aux_sym_6589, v0, ev⟩ := aux_ne_zero_lem_662 u (O.comap (α : B →+* L))
    have q : ∀ a, (O.comap (α : B →+* L)).valuation a ≤ ht b _ → O.valuation (α a) ≤ O.valuation (α (v ^ C / φ)) := fun a q => aux_sym_5049 (α : B →+* L) O (by
      rw [map_div₀, le_div_iff₀ ((Valuation.pos_iff _).2 aux_sym_5027), map_pow, ev, mul_comm]
      exact (mul_le_mul' le_rfl q).trans d)
    refine ⟨α (v ^ C / φ), (map_ne_zero α).2 (div_ne_zero (pow_ne_zero _ v0) aux_sym_5027), ⟨_, m _ (Submodule.pow_mem_pow _ (show v ∈ U from ?_) _) _ h1, by rw [← map_mul, mul_div_cancel₀ _ aux_sym_5027, mul_one]⟩,
      aux_sym_2116 (by simpa using q 1 ((map_one _).trans_le (aux_le_lem_338 _ _))) fun i => e' i ▸ q _ (aux_le_lem_7029 _ _ i)⟩
    rcases aux_sym_6589 with rfl | ⟨a, rfl⟩
    exacts [h1, h a]
end
set_option maxHeartbeats 400000 in
theorem aux_decl_21 (hP : auxDef_12860) (hD : auxDef_2625) (hC : auxDef_3520) {F Ω R B σ₀ : Type} [Field F] [CharZero F] [Field Ω] [Field R] [Field B] [Algebra F Ω] [Algebra Ω R] [Algebra F R]
    [IsScalarTower F Ω R] [Algebra Ω B] [Algebra F B] [IsScalarTower F Ω B] [Fintype σ₀] (aux_sym_10732 : AuxNs15 Ω R) (ge : AuxNs360 Ω R) {r : ℕ} {ψ : Fin r → R} (bi : auxDef_6619 Ω ψ)
    {m l s C : ℕ} (c : ℕ) (hm : 0 < m) (b : Fin l → Ω) (hs : 4 ≤ s) (j : Fin s × Fin r → R →ₐ[Ω] B) (pj : AuxNs216 j) (al : Algebra.IsAlgebraic (Φ F ψ j) B) {u : σ₀ → B}
    (hu : ∀ i, ∃ π : Equiv.Perm _, aux_sym_1028 ψ (j ∘ π) / aux_sym_1028 ψ j = u i) (aux_sym_6869 : aux_sym_8534 F u (algebraMap Ω B ∘ b) C) :
    auxDef_3532 F Ω R (((Fin ((C + 1) * m + m) ⊕ Fin (c * (C + 1) + c)) × Fin s) × Fin r) fun L _ _ _ _ ι => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → L) (D : σ → Derivation F L L)
      (g : Ω), g ≠ 0 → AuxStruct153 z D → (∀ π : Equiv.Perm _, AuxStruct77 D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) (g • aux_sym_1028 ψ (ι ∘ π))) → auxDef_13048 F (Φ F ψ ι) ∧ Algebra.IsAlgebraic (Φ F ψ ι) L := by
  intro L _ _ _ _ ι h_step_20337 σ _ _ z D g aux_sym_6713 aux_sym_4243 hg
  obtain ⟨aux_sym_3336, -⟩ := hC F Ω R aux_sym_10732 ge r ψ bi _ B j pj
  obtain ⟨p, θ, φ, χ, aux_sym_1305, dp, h_step_13731, aux_sym_5027, aux_sym_6869⟩ := aux_sym_6869
  have h1 : (1 : B) ∈ Submodule.span F (range fun π : Equiv.Perm (Fin s × Fin r) => aux_sym_1028 ψ (j ∘ π) / aux_sym_1028 ψ j) := Submodule.subset_span ⟨1, by simp only [Equiv.Perm.coe_one, Function.comp_id, div_self aux_sym_3336]⟩
  have h2 := fun i => Submodule.subset_span (R := F) (mem_range.2 (hu i))
  have le : adjoin F (range u) ≤ Φ F ψ j := adjoin.mono _ _ _ (range_subset_iff.2 hu)
  have pos : 0 < (C + 1) * m + m := Nat.add_pos_right _ hm
  obtain ⟨aux_sym_3389, -⟩ := hC F Ω R aux_sym_10732 ge r ψ bi _ L ι h_step_20337
  choose α β hα cα hβ using aux_lem_221 (F := F) hP hC aux_sym_10732 ge bi pj h_step_20337
  have im := fun l => aux_sym_4418 ((β l).comp (IntermediateField.inclusion le).toRingHom) (α l : B →+* L) (fun a => hβ l (IntermediateField.inclusion le a)) (θ := θ)
  have top : ∀ l, adjoin (Φ F ψ ι) {(α l : B →+* L) θ} = ⊤ := fun l => gen hC aux_sym_10732 ge bi hs h_step_20337 l _ fun i a =>
    (congrArg (· ∈ adjoin (Φ F ψ ι) {(α l : B →+* L) θ}) (hα l i a)).mp ((im l).1 h_step_13731 (j i a))
  have aux_sym_7136 : ∀ l {O}, Over F O → Over F (O.comap (α l : B →+* L)) := fun l O o a => show α l _ ∈ O from (α l).commutes a ▸ o a
  have a0 : IsIntegral (Φ F ψ ι) ((α (.inl ⟨0, pos⟩) : B →+* L) θ) := (al.isAlgebraic θ).isIntegral.map_of_comp_eq (β _) _ (RingHom.ext (hβ _))
  have aux_sym_5290 := of_poly_aeval_lem_13 (top _) (minpoly.monic a0) (minpoly.aeval _ _)
  obtain ⟨x, hx⟩ : ∃ x : Equiv.Perm (((Fin ((C + 1) * m + m) ⊕ Fin (c * (C + 1) + c)) × Fin s) × Fin r) → Φ F ψ ι, ∀ π, algebraMap _ L (x π) = aux_sym_1028 ψ (ι ∘ π) / aux_sym_1028 ψ ι :=
    ⟨fun π => ⟨aux_sym_1028 ψ (ι ∘ π) / aux_sym_1028 ψ ι, subset_adjoin _ _ ⟨π, rfl⟩⟩, fun _ => rfl⟩
  have aux_sym_6249 : adjoin F (range x) = ⊤ := eq_of_intermediate_field_lem_2 (E := Φ F ψ ι) rfl x (range_subset_iff.2 fun π => ⟨π, hx π⟩)
  obtain ⟨w, hw⟩ : ∃ w : Option σ₀ → Φ F ψ j, ∀ a, algebraMap _ B (w a) = a.elim (MvPolynomial.aeval u p)⁻¹ u := ⟨fun a => a.elim
    ⟨_, le (inv_mem (algebra_adjoin_le_adjoin F _ ((Algebra.adjoin_range_eq_range_aeval F u).ge ⟨p, rfl⟩)))⟩ fun i => ⟨_, le (subset_adjoin _ _ ⟨i, rfl⟩)⟩, fun a => by cases a <;> rfl⟩
  have aux_sym_8790 : ∀ l a, algebraMap _ L (β l (w a)) = α l (a.elim (MvPolynomial.aeval u p)⁻¹ u) := fun l a => (hβ l _).trans (congrArg (α l) (hw a))
  have aux_sym_4746 : g • aux_sym_1028 ψ ι ≠ 0 := smul_ne_zero aux_sym_6713 aux_sym_3389
  have aux_sym_10825 : (g • aux_sym_1028 ψ ι) ^ (C + 1) * (∏ l, α l (l.elim (fun _ => MvPolynomial.aeval u p) fun _ => φ)) * (g • aux_sym_1028 ψ ι) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ aux_sym_4746) (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero (α l)).2 (by cases l; exacts [aux_sym_1305, aux_sym_5027]))) aux_sym_4746
  refine ⟨hD F (Φ F ψ ι) L σ _ _ z D x _ (fun l a => β (.inl l) (w a)) _ aux_sym_4243 (aux_lem_18727 aux_sym_6249) aux_sym_5290 pos aux_sym_10825 (fun l => ⟨_, _, top _, fun O o h => (im (.inl l)).2 O χ ?_⟩) fun O o => ?_, aux_sym_5290⟩
  · have h : ∀ a : Option σ₀, a.elim (MvPolynomial.aeval u p)⁻¹ u ∈ O.comap (α (.inl l) : B →+* L) := fun a => show α _ _ ∈ O from aux_sym_8790 _ a ▸ h a
    have o := aux_sym_7136 (.inl l) o
    generalize O.comap (α (.inl l) : B →+* L) = O at h o ⊢
    refine (aux_sym_6869 O o).2 (fun i => h (some i)) (le_antisymm ((O.valuation_le_one_iff _).2 (MvPolynomial.eval₂_mem (fun _ _ => o _) fun i => h (some i))) ?_)
    have := (O.valuation_le_one_iff _).2 (h none)
    rwa [Option.elim, map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 aux_sym_1305)] at this
  have h0 : ∀ π : Equiv.Perm _, aux_sym_6738 D O m (g • aux_sym_1028 ψ ι * (aux_sym_1028 ψ (ι ∘ π) / aux_sym_1028 ψ ι)) (ht (algebraMap Ω L ∘ b) O ^ c) := fun π => by
    rw [smul_mul_assoc, mul_div_cancel₀ _ aux_sym_3389]
    exact hg π O o
  have h3 : aux_sym_6738 D O m (g • aux_sym_1028 ψ ι) (ht (algebraMap Ω L ∘ b) O ^ c) := by
    have := hg 1 O o
    rwa [Equiv.Perm.coe_one, Function.comp_id] at this
  have q := fun l => aux_sym_62 h1 h2 aux_sym_1305 (aux_sym_5331 h1 h2 dp) aux_sym_5027 (α l) (w := algebraMap _ L ∘ fun a => β l (w a)) (aux_sym_8790 l) (b' := algebraMap Ω L ∘ b) (fun i => cα l (b i)) (aux_sym_6869 _ (aux_sym_7136 l o.2)).1
  choose v v0 v1 v2 using fun l => (q (.inl l)).1
  choose v' aux_sym_6643 aux_sym_3055 aux_sym_2416 using fun l => (q (.inr l)).2
  simp only [← v2]
  exact aux_sym_8178 o.2 α _ (algebraMap _ L ∘ x) (v := Sum.elim v v') (Sum.forall.2 ⟨v0, aux_sym_6643⟩) (Sum.forall.2 ⟨v1, aux_sym_3055⟩) h3
    (fun π => by rw [Function.comp_apply, hx]; exact h0 π) (fun π => by rw [aux_sym_10405 α hα π]; exact h0 _) aux_sym_2416
theorem fin (hF : auxDef_12162) (hR : auxDef_3761) (hP : auxDef_12860) (hD : auxDef_2625) (hN : auxDef_13854) (hC : auxDef_3520) {k Ω R τ κ : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R]
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] {t : τ → Ω} {y : κ → R} (h_step_24963 : AuxNs15 k Ω) (tb : IsTranscendenceBasis k t) (aux_sym_10732 : AuxNs15 Ω R) (ty : IsTranscendenceBasis Ω y) (ge : AuxNs360 Ω R)
    {m c r l N₀ : ℕ} (hm : 0 < m) {b : Fin l → Ω} (aux_sym_3823 : range b ⊆ range t) {ψ : Fin r → R} (bi : auxDef_6619 Ω ψ)
    (hb : ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), auxDef_3532 k Ω R (Λ × Fin r) fun _ _ _ _ _ ι => aux_sym_8606 k t y ι m c b (g • aux_sym_1028 ψ ι)) (h4 : 4 ≤ N₀) (C : ℕ → ℕ)
    (hB : ∀ N ≥ N₀, ∀ (A : Set τ) [Fintype ↥Aᶜ] (F : IntermediateField k Ω), F = adjoin k (t '' A) → auxDef_3532 F Ω R (Fin N × Fin r) fun B _ _ _ _ j => let z := Z (fun i : ↥Aᶜ => t i) y j
      Algebra.IsAlgebraic (adjoin Ω (Φ F ψ j : Set B)) B ∧ ∀ D, AuxStruct153 (k := F) z D → ∀ u : ↥Aᶜ ⊕ (Fin N × Fin r) × κ → B, IsTranscendenceBasis F u →
        (∀ i, ∃ g g', AuxStruct77 D m (fun O => ht z O ^ c) g ∧ AuxStruct77 D m (fun O => ht z O ^ c) g' ∧ g / g' = u i) → aux_sym_8534 F u z (C N)) :
    ∃ i ≤ card τ, auxDef_3532 k Ω R (Fin ((aux_sym_8270 C m c)^[i + 1] N₀ * r)) fun L _ _ _ _ _ => ∃ W : IntermediateField k L, auxDef_13048 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L := by
  classical
  have := aux_sym_7755 k Ω
  obtain ⟨i, hi, A, aux_sym_4537, aux_sym_6281⟩ := aux_decl_503 (fun i A => ∀ (Λ : Type) [Fintype Λ], card Λ ≤ (aux_sym_8270 C m c)^[i] N₀ → auxDef_3532 k Ω R (Λ × Fin r) fun L _ _ _ _ ι => AlgebraicIndepOn (Φ k ψ ι) (algebraMap Ω L ∘ t) A)
    fun _ Λ _ _ L _ _ _ _ ι _ => algebraicIndependent_empty_type
  refine ⟨i, hi, ?_⟩
  have h5 := aux_sym_2349 C hm c N₀ i
  rw [Function.iterate_succ_apply'] at aux_sym_4537 ⊢
  generalize (aux_sym_8270 C m c)^[i] N₀ = N at aux_sym_4537 aux_sym_6281 h5
  obtain ⟨F, n, s, e, hs, top, aux_sym_6664, h_step_55982⟩ := aux_sym_23 tb A
  have aux_sym_8653 : F = adjoin k (t '' A) := by
    rw [← F.lift_top, ← top, lift_adjoin, ← range_comp, image_eq_range, ← e.surjective.range_comp]
    exact congrArg (adjoin k <| range ·) (funext hs)
  have := aux_sym_7755 k F
  have aux_sym_6470 : ∀ (L : Type) [Field L] [Algebra Ω L], ∀ i ∈ A, algebraMap Ω L (t i) ∈ range (algebraMap F L) := fun L _ _ i hi =>
    ⟨s (e.symm ⟨i, hi⟩), congrArg (algebraMap Ω L) ((hs _).trans (by rw [e.apply_symm_apply]))⟩
  have aux_sym_8294 : ∀ (L : Type) [Field L] [Algebra Ω L] (E : IntermediateField F L), ∀ i ∈ A, IsAlgebraic E (algebraMap Ω L (t i)) := fun L _ _ E i hi => by
    obtain ⟨a, ha⟩ := aux_sym_6470 L i hi
    exact aux_sym_9163 (ha ▸ E.algebraMap_mem a)
  have aux_sym_10862 : ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], auxDef_3532 k Ω R (Λ × Fin r) fun L _ _ _ _ ι => ∃ g ≠ (0 : Ω), ∃ D, AuxStruct153 (k := F) (Z (fun i : ↥Aᶜ => t i) y ι) D ∧
      ∀ π : Equiv.Perm _, AuxStruct77 D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) (g • aux_sym_1028 ψ (ι ∘ π)) := fun Λ _ _ L _ _ _ _ ι h_step_20337 => by
    obtain ⟨g, aux_sym_6713, hg⟩ := hb Λ
    obtain ⟨fL, -, -, h_step_53533, -⟩ := hP.2 Ω R aux_sym_10732 ge L _ ι h_step_20337
    have aux_sym_3294 : AuxNs15 k L := AuxNs15.trans h_step_24963 fL
    obtain ⟨D', h_step_34257, -⟩ := (hF F L (AuxNs15.top F aux_sym_3294) _ (Z (fun i : ↥Aᶜ => t i) y ι) (alg_hom_lem_93 h_step_55982 (h_step_53533 κ y ty))).1
    refine ⟨g, aux_sym_6713, D', h_step_34257, fun π O o => ?_⟩
    obtain ⟨-, -, -, h_step_29210, -⟩ := hP.2 Ω R aux_sym_10732 ge L _ (ι ∘ π) (of_alg_hom_lem_101 h_step_20337 π)
    obtain ⟨D₁, f₁, -⟩ := (hF k L aux_sym_3294 _ (Z t y (ι ∘ π)) (alg_hom_lem_93 tb (h_step_29210 κ y ty))).1
    let ε := (Function.Embedding.subtype (· ∈ Aᶜ)).sumMap (π.symm.toEmbedding.prodMap (Function.Embedding.refl κ))
    have e1 : Z t y (ι ∘ π) ∘ ε = Z (fun i : ↥Aᶜ => t i) y ι := funext (by
      rintro (i | ⟨q, a⟩)
      · rfl
      · exact congrArg (fun q => ι q (y a)) (π.apply_symm_apply q))
    have e2 : ∀ i ∉ range ε, Z t y (ι ∘ π) i ∈ range (algebraMap F L) := by
      rintro (i | ⟨q, a⟩) h
      · exact aux_sym_6470 L i (by_contra fun hi => h ⟨.inl ⟨i, hi⟩, rfl⟩)
      · exact (h ⟨.inr (π q, a), congrArg (fun q => Sum.inr (q, a)) (π.symm_apply_apply q)⟩).elim
    exact ((hR k F L _ _ _ D₁ D' ε f₁ (by rw [e1]; exact h_step_34257) e2).2 O o _ _ _).1 (hg L _ (of_alg_hom_lem_101 h_step_20337 π) D₁ f₁ O o.aux_decl_44)
  obtain ⟨B, _, _, j, pj⟩ := hP.1 Ω R aux_sym_10732 (Fin N × Fin r)
  obtain ⟨aux_sym_3336, le, -⟩ := hC F Ω R aux_sym_10732 ge r ψ bi (Fin N) B j pj
  have ev : ∀ i, IsAlgebraic (Φ F ψ j) (algebraMap Ω B (t i)) := fun i => by
    by_cases hi : i ∈ A
    · exact aux_sym_8294 B _ i hi
    refine by_contra fun q => aux_sym_6281 i hi fun Λ _ hs L _ _ _ _ ι h_step_20337 => by_contra fun nd => q ?_
    obtain ⟨ε⟩ : Nonempty (Λ × Fin r ↪ Fin N × Fin r) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin N]; exact Nat.mul_le_mul_right _ hs)
    obtain ⟨-, -, -, -, -, -, aux_sym_1102⟩ := hP.2 Ω R aux_sym_10732 ge L _ ι h_step_20337
    obtain ⟨α, hα⟩ := aux_sym_1102 B _ j ε pj
    have n1 : IsAlgebraic (adjoin (Φ k ψ ι) ((algebraMap Ω L ∘ t) '' A)) (algebraMap Ω L (t i)) :=
      isAlgebraic_adjoin_iff.2 (by_contra fun h => nd ((AlgebraicIndepOn.insert_iff hi).2 ⟨aux_sym_4537 Λ (hs.trans (aux_le_lem_7285 C hm c N)) L ι h_step_20337, h⟩))
    have a1 : ∀ a : Φ k ψ ι, IsAlgebraic (Φ F ψ j) ((α : L →+* B) (algebraMap _ L a)) := fun a =>
      aux_sym_9163 (le Λ ε (aux_lem_18244 ψ (α.restrictScalars F) (j' := j ∘ ε) hα a (aux_lem_32949 ψ F ι a a.2)))
    have a2 : ∀ a ∈ (algebraMap Ω L ∘ t) '' A, IsAlgebraic (Φ F ψ j) ((α : L →+* B) a) := by
      rintro _ ⟨i', h, rfl⟩
      exact (congrArg (IsAlgebraic (Φ F ψ j)) (α.commutes (t i'))).mpr (aux_sym_8294 B _ i' h)
    exact (congrArg (IsAlgebraic (Φ F ψ j)) (α.commutes (t i))).mp (of_ring_hom_alg_hom_lem_12 (α : L →+* B) a1 a2 n1)
  obtain ⟨aux_sym_6438, hB⟩ := hB N h5 A F aux_sym_8653 B j pj
  have al : Algebra.IsAlgebraic (Φ F ψ j) B := by
    have a1 : ∀ d : k, IsAlgebraic (Φ F ψ j) (algebraMap Ω B (algebraMap k Ω d)) := fun d => aux_sym_9163 ((Φ F ψ j).algebraMap_mem (algebraMap k F d))
    have a3 : ∀ a : Ω, IsAlgebraic (Φ F ψ j) (RingHom.id B (algebraMap Ω B a)) := fun a => of_ring_hom_alg_hom_lem_12 (algebraMap Ω B) a1 (forall_mem_range.2 ev) (tb.isAlgebraic_field.isAlgebraic a)
    exact ⟨fun x => of_ring_hom_alg_hom_lem_12 (RingHom.id B) a3 (fun x hx => aux_sym_9163 hx) (aux_sym_6438.isAlgebraic x)⟩
  obtain ⟨g, aux_sym_6713, D, aux_sym_9992, hg⟩ := by
    letI := ((algebraMap Ω B).comp (algebraMap k Ω)).toAlgebra
    exact @aux_sym_10862 (Fin N) _ _ B _ _ _ (.of_algebraMap_eq fun _ => rfl) j pj
  have hz : ∀ O, Over F O → ht (algebraMap Ω B ∘ b) O ≤ ht (Z (fun i : ↥Aᶜ => t i) y j) O := fun O o => aux_sym_2116 (aux_le_lem_338 _ _) fun a => by
    obtain ⟨i, e⟩ := aux_sym_3823 ⟨a, rfl⟩
    rw [Function.comp_apply, ← e]
    by_cases hi : i ∈ A
    · obtain ⟨d, e⟩ := aux_sym_6470 B i hi
      exact ((O.valuation_le_one_iff _).2 (e ▸ o d)).trans (aux_le_lem_338 _ _)
    · exact aux_le_lem_7029 (Z (fun i : ↥Aᶜ => t i) y j) O (.inl ⟨i, hi⟩)
  have := isAlgebraic_adjoin_iff_top.1 al
  obtain ⟨S, hS, aux_sym_569⟩ := exists_isTranscendenceBasis_subset (R := F) (range fun π : Equiv.Perm (Fin N × Fin r) => aux_sym_1028 ψ (j ∘ π) / aux_sym_1028 ψ j)
  obtain ⟨η⟩ := Cardinal.eq.1 (aux_sym_9992.tb.cardinalMk_eq aux_sym_569)
  have hu := fun i => hS (η i).2
  have hg' := fun π O (o : aux_sym_10287 F O) => (hg π O o).mono (pow_le_pow_left' (hz O o.2) c)
  obtain ⟨p, θ, φ, χ, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ := hB D aux_sym_9992 _ (aux_sym_569.comp_equiv η) fun i => let ⟨π, e⟩ := hu i; ⟨_, _, hg' π, hg' 1, by
    rw [Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero _).2 aux_sym_6713)]; exact e⟩
  have aux_sym_6281 := aux_decl_21 hP hD hC aux_sym_10732 ge bi c hm b (h4.trans h5) j pj al hu ⟨p, θ, φ, χ, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, fun O o => ⟨(mul_le_mul' le_rfl (hz O o)).trans (aux_sym_7089 O o).1, (aux_sym_7089 O o).2⟩⟩
  intro L _ _ _ _ ι₀ p₀
  have cd : card ((Fin ((C N + 1) * m + m) ⊕ Fin (c * (C N + 1) + c)) × Fin N) = aux_sym_8270 C m c N := by simp [aux_sym_8270]
  obtain ⟨ι, h_step_20337⟩ : ∃ ι : ((Fin ((C N + 1) * m + m) ⊕ Fin (c * (C N + 1) + c)) × Fin N) × Fin r → R →ₐ[Ω] L, AuxNs216 ι :=
    ⟨_, of_alg_hom_lem_101 p₀ (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, cd, Fintype.card_fin]))⟩
  obtain ⟨g, aux_sym_6713, D', h_step_34257, hg⟩ := aux_sym_10862 _ L ι h_step_20337
  have aux_sym_6281 := aux_sym_6281 L ι h_step_20337
  obtain ⟨g1, g2⟩ := @aux_sym_6281 _ (_) (_) _ D' g aux_sym_6713 h_step_34257 hg
  have aux_sym_5436 : AlgebraicIndependent (Φ k ψ ι) (algebraMap F L ∘ s) := by
    have := AlgebraicIndependent.comp (aux_sym_4537 _ cd.le L ι h_step_20337) e e.injective
    rwa [show algebraMap F L ∘ s = _ from funext fun i => congrArg (algebraMap Ω L) (hs i)]
  obtain ⟨φ, h_step_7997, h_step_48764⟩ := aux_decl_202 (W := Φ k ψ ι) (E := Φ F ψ ι) rfl rfl aux_sym_6664 aux_sym_5436
  refine ⟨Φ k ψ ι, hN k F (Φ F ψ ι) (Φ k ψ ι) φ n s aux_sym_6664.1 top (intermediate_field_lem_23 (E := Φ k ψ ι) rfl) ⟨h_step_7997, h_step_48764⟩ g1, ⟨fun x => ?_⟩⟩
  have a1 : ∀ a : F, IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) (RingHom.id L (algebraMap F L a)) := fun a => aux_sym_9163 (IntermediateField.algebraMap_mem _ (a : Ω))
  have a2 : ∀ a ∈ range fun π : Equiv.Perm _ => aux_sym_1028 ψ (ι ∘ π) / aux_sym_1028 ψ ι, IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) (RingHom.id L a) :=
    fun a h => aux_sym_9163 (subset_adjoin Ω _ (subset_adjoin k _ h))
  exact of_ring_hom_alg_hom_lem_12 (RingHom.id L) a1 a2 (g2.isAlgebraic x)
end AuxNs2186.AuxNs987.V
