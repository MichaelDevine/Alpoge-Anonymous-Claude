import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly132
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank12
import Proofs.Matrix.MatrixSubgroupFinset

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.AuxNs64.P
open aux_sym_6671.aux_sym_4702 Matrix
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext
open AuxNs6498 (aux_sym_10430 Eqv AuxNs104 aux_sym_3395 aux_decl_38)

variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem aux_lem_9917 (h : aux_sym_3372 P) (k : aux_sym_3372 Q) : aux_sym_3372 fun p V => P p V ∧ Q p V := by
  obtain ⟨⟨N, a, b⟩, N', c, d⟩ := h, k
  exact ⟨N * N', Nat.mul_pos a c, fun p hp n V v => ⟨b p hp (fun e => n (e.mul_right _)) V v, d p hp (fun e => n (e.mul_left _)) V v⟩⟩
theorem aux_lem_12036 {T : aux_sym_6157} (m : T.aux_sym_6412) (it : auxDef_3881) {x : T.X} (h : m.AuxNs243 aux_sym_4014 x) : aux_sym_3372 fun _ V => 1 ∉ m.aux_sym_251 V ⊤ → m.aux_sym_3628 V x := by
  obtain ⟨S, a, -, N, b, c⟩ := it T m 0 {x} (fun _ e => e ▸ h) fun f k d z => by
    obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval aux_sym_4014 m.z).le ((m.full f).1 k)
    have e : ∀ P : MvPolynomial m.κ aux_sym_4014, (T.aux_sym_9676 (MvPolynomial.aeval m.z P)).coeff 0 = algebraMap aux_sym_4014 T.R (P.coeff 0) := fun P => by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add P Q a b => simp [a, b]
      | mul_X P i _ => simp [aux_eq_lem_15515 (m.aux_sym_7014 i), ← MvPolynomial.constantCoeff_eq]
    have q := (Polynomial.coeff_monomial_same 0 _).symm.trans ((congrArg (·.coeff 0) (aux_eq_lem_15515 d)).symm.trans (e P))
    have := z x rfl
    rw [q, AlgHom.commutes, map_eq_zero] at this
    rw [q, this, map_zero]
  exact ⟨N, b, fun p hp n V v o => by_contra fun k => o ((c p hp n V v).1 1 (fun s x => by simp) fun y e =>
    absurd ((c p hp n V v).2 y e) (a e ▸ k))⟩
theorem aux_lem_8770 {D : AuxStruct54} {d e : ℕ} {α} (h : aux_sym_10430 D D d α) (e0 : 0 < e) : aux_sym_10430 D D (d * e) α := by
  obtain ⟨a, b, β, c, f, g, k⟩ := h
  have : ∀ q : ℚ, (d * q).den = 1 → ((d * e : ℕ) * q).den = 1 := fun q z => by
    rw [Nat.cast_mul, mul_right_comm, ← Rat.den_eq_one_iff _ |>.1 z, ← Int.cast_natCast e, ← Int.cast_mul, Rat.den_intCast]
  exact ⟨Nat.mul_pos a e0, b, β, c, f, g, fun i j => ⟨this _ (k i j).1, this _ (k i j).2⟩⟩

theorem aux_lem_11085 {D : AuxStruct54} {M : ℕ} {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 M) : aux_sym_10430 D D 1 (aux_sym_3395 γ.1) := by
  have k := fun γ h => ((L.aux_lem_8125 D M).2 γ (((L.aux_lem_8125 D M).1 γ).1 h).1).2.2
  have e : ∀ a b : aux_sym_5527 D.n, a * b = 1 → aux_sym_3395 a.1 * aux_sym_3395 b.1 = 1 := fun a b e =>
    (map_mul (Int.castRingHom ℚ).mapMatrix a.1 b.1).symm.trans (by rw [← Units.val_mul, e, Units.val_one, map_one])
  exact ⟨one_pos, k γ h, aux_sym_3395 γ⁻¹.1, k _ (inv_mem h), e _ _ (inv_mul_cancel γ), e _ _ (mul_inv_cancel γ), fun i j =>
    ⟨by simp, by simp [-coe_units_inv]⟩⟩

theorem aux_lem_20454 : aux_decl_648 := by
  classical
  intro sp _ co it aux_sym_6886 aux_sym_5630 nb cp de ta D 𝔱 ρ C M T o m on M0 aux_sym_7414 is
  obtain ⟨K₀, π, s, d₀, sp⟩ := sp T m
  obtain ⟨d, F, -, co⟩ := co T m K₀ π s d₀
  obtain ⟨x, x1, aux_sym_9368, de⟩ := de D 𝔱 ρ C M T o m on M0 aux_sym_7414 is
  obtain ⟨v, v1, ta⟩ := ta D 𝔱 ρ C M T o m on M0 aux_sym_7414 is x x1
  have al : ∀ f, T.ev x f ∈ aux_sym_4014 := fun f => mem_algebraicClosure_iff.2 (((m.aux_lem_5776 f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict aux_sym_4014 fun a => m.aux_sym_4136 (S := aux_sym_4014.toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x _ ∈ aux_sym_4014 by rw [AlgHom.commutes]; exact c.2) aux_sym_9368 a.2) (T.ev x : T.R →+* ℂ) rfl).isAlgebraic.restrictScalars ℚ)
  obtain ⟨S, S1, aux_sym_7370, it'⟩ := it T m (d + 2) {y | ∃ g, Commute (o.mat g) (aux_sym_3395 ρ.ω) ∧ g • x = y} (by
    rintro _ ⟨g, -, rfl⟩ i
    rw [← inv_inv g, ← aux_eq_lem_303]
    exact al _) fun f _ k z => de _ f k fun g c => z _ ⟨g, c, rfl⟩
  have := (aux_sym_7370.insert x).to_subtype
  choose g g1 g2 using fun y : ↥(insert x S) => show ∃ g, Commute (o.mat g) (aux_sym_3395 ρ.ω) ∧ g • x = y.1 from
    y.2.elim (fun e => ⟨1, by simp, (one_smul _ _).trans e.symm⟩) fun e => S1 e
  choose e he using fun g => (o.inj.2 _).1 ⟨g, rfl⟩
  have := Fintype.ofFinite ↥(insert x S)
  have e0 : 0 < e 1 * ∏ y, e (g y) := Nat.mul_pos (he 1).1 (Finset.prod_pos fun y _ => (he _).1)
  have e1 : ∀ y, aux_sym_10430 D D (e 1 * ∏ y, e (g y)) (o.mat (g y)) := fun y => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y), mul_left_comm]
    exact aux_lem_8770 (he _) (Nat.mul_pos (he 1).1 (Finset.prod_pos fun y _ => (he _).1))
  have e2 := aux_lem_8770 (he 1) (Finset.prod_pos (s := .univ) fun y _ => (he (g y)).1)
  generalize e 1 * ∏ y, e (g y) = e at e0 e1 e2
  have := d₀.1
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := Set.range fun q : ↥(insert x S) × m.κ => T.ev q.1 (m.z q.2)) (by
    rintro _ ⟨q, rfl⟩
    simp only [← g2]
    rw [← inv_inv (g _), ← aux_eq_lem_303]
    exact (mem_algebraicClosure_iff.1 (al _)).isIntegral)
  obtain ⟨K, K1, K2, aux_sym_5953⟩ : ∃ K, K₀ ≤ K ∧ FiniteDimensional ℚ K ∧ ∀ y ∈ insert x S, m.AuxNs243 K y := ⟨K₀ ⊔ .adjoin ℚ
    (Set.range fun q : ↥(insert x S) × m.κ => T.ev q.1 (m.z q.2)), le_sup_left, IntermediateField.finiteDimensional_sup _ _,
    fun y a i => le_sup_right (a := K₀) (IntermediateField.subset_adjoin ℚ _ ⟨(⟨y, a⟩, i), rfl⟩)⟩
  obtain ⟨N, aux_sym_3759, H⟩ := aux_lem_9917 (aux_lem_9917 (aux_lem_9917 (sp K K1 K2).2 (cp D 𝔱 ρ C M T o m on M0 aux_sym_7414 is)) (aux_lem_9917 it' (aux_lem_12036 m it aux_sym_9368)))
    (nb D 𝔱 ρ M M0 aux_sym_7414 on.2.1)
  refine ⟨K, e ^ 2, x, K2, pow_pos e0 2, x1, aux_sym_5953 x (.inl rfl), N * e, Nat.mul_pos aux_sym_3759 e0, fun p hp n V h => ?_⟩
  obtain ⟨⟨⟨aux_sym_1573, cp⟩, ⟨aux_sym_7635, aux_sym_4725⟩, pt⟩, nb⟩ := H p hp (fun e => n (e.mul_right _)) V h
  replace pt := pt ((Ideal.ne_top_iff_one _).1 aux_sym_1573.aux_sym_9431.ne_top)
  have G : AuxStruct77 m V p := ⟨hp, K, π, s, (sp K K1 K2).1, aux_sym_1573⟩
  have h_step_34526 := fun σ => (nb σ).1 T.G o.mat m.Γ (fun g => by simpa only [one_mul, mul_one] using is.aux_sym_5807 g)
    fun γ a => (o.inj.2 _).2 ⟨1, aux_lem_11085 a⟩
  refine ⟨G, cp, pt, h_step_34526, fun hK h κ _ r δ R tor => ?_⟩
  have mem : ∀ j g, aux_sym_10430 D D e (o.mat g) → Commute (o.mat g) (aux_sym_3395 ρ.ω) → g * δ j * g⁻¹ ∈ o.mat ⁻¹' ρ.H V p M (ρ.J (j.cast o.can.2)) :=
    fun j g a b => by
      rw [Set.mem_preimage, map_mul, map_mul]
      exact (nb _).2 h e _ _ _ ((hp.coprime_iff_not_dvd.2 fun e => n (e.mul_left _)).symm) a (by
        rw [← map_mul, mul_inv_cancel, map_one]) b (tor j)
  have m1 := fun j => mem j 1 e2 (by simp)
  simp only [one_mul, inv_one, mul_one] at m1
  choose t l l1 aux_sym_1247 aux_sym_2187 aux_sym_3490 aux_sym_10256 using fun j => ta (δ j) (tor j).2.1
  have lv : ∀ j i, V.valuation (l j (ρ.J i)) = if i = j.cast o.can.2 then V.valuation p else 1 := fun j i => by
    have := (tor j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
      rw [ρ.wt]; simp [eq_comm]) (l1 j _)
    split_ifs at this ⊢ <;> simpa using this
  have T1 := fun j => aux_sym_5630 T m m V p κ κ r r G G R R o.can.1 cp _ (h_step_34526 _) _ (m1 j) (t j) x (by
      obtain ⟨i, z⟩ := aux_eq_lem_11235 pt
      have q := aux_sym_2165 (t j) (δ j • x) i
      rw [aux_sym_2187, ← inv_inv (δ j), ← aux_eq_lem_303] at q
      rw [eq_div_of_mul_eq (right_ne_zero_of_mul (q ▸ (aux_iff_lem_1376.1 z).1)) q.symm]
      exact div_mem (al _) (al _))
    (by simpa [lv] using congrArg V.valuation (aux_sym_1247 j)) ⟨pt, (aux_sym_2187 j).symm ▸ pt⟩
  choose Φ φ pf using fun j => (T1 j).1
  have fa : AuxStruct302 p r x t δ Φ φ := ⟨pf, ⟨pt, fun j => ⟨aux_sym_2187 j, fun i => aux_sym_10256 i _ (tor j).2.1⟩⟩, v, fun j i => l j (ρ.J (i.cast o.can.2)), v1,
    fun j i => ⟨aux_sym_3490 j _ (pf j).pb i, (lv j _).trans (if_congr (Fin.cast_inj _) rfl rfl)⟩⟩
  obtain ⟨F', -, aux_sym_5369, aux_sym_4354⟩ := co K V p K1 (sp K K1 K2).1 aux_sym_1573 κ r R
  refine ⟨t, Φ, φ, fa, aux_sym_6886 T m m V p κ κ r r G G R R o.can.1 cp x t δ Φ φ fa d F' S aux_sym_5369 (aux_sym_4354 1) aux_sym_7635 fun y a =>
    ⟨aux_sym_4725 y a, fun i => hK _ (aux_sym_5953 y (.inr a) i) ((aux_sym_4725 y a).1 i), fun j => ?_⟩⟩
  obtain ⟨γ, b, c⟩ := (T1 j).2 m.Γ le_rfl (by simp) (by simpa using hp.ne_one) _ (m1 j) _ (mem j _ (e1 ⟨y, .inr a⟩) (g1 _))
  refine ⟨_, c, γ⁻¹, inv_mem b, ?_⟩
  have q := g2 ⟨y, .inr a⟩
  generalize g ⟨y, .inr a⟩ = g at q
  obtain rfl : g • x = y := q
  simp [mul_smul, ← T.aux_sym_1126, (T.aux_sym_1126 _ _ _).trans (aux_sym_2187 j)]

end aux_sym_6671.AuxNs64.P
