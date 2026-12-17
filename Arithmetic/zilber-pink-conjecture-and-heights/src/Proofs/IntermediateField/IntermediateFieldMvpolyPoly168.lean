import Proofs.MvPolynomial.MvpolyPolyRingHom86
import Proofs.MvPolynomial.MvpolyPolyMatrix237
import Proofs.MvPolynomial.MvpolyPolyMatrixDefs7
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq24
import Proofs.IntermediateField.IntermediateFieldMatrixDetLe9
import Proofs.MvPolynomial.MvpolyPolyMatrixEq94

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_4729.M.AuxNs757
open aux_sym_6671 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_9577 aux_sym_6671.AuxNs6506 aux_sym_6671.AuxNs64 MvPolynomial Set Function Matrix AuxNs924
open Algebra (adjoin subset_adjoin adjoin_le)
open Fintype (card)
variable {T : aux_sym_6157} (m : T.aux_sym_6412) {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ} {B b : ℕ}

theorem hom (t : Finset (m.κ →₀ ℕ)) (c : (m.κ →₀ ℕ) → aux_sym_4014) (n : ℕ) (h : ∑ d ∈ t, c d • d.prod (fun i n => m.z i ^ n) = 0) :
    ∑ d ∈ t with d.degree = n, c d • d.prod (fun i n => m.z i ^ n) = 0 := by
  have g : ∀ d : m.κ →₀ ℕ, T.aux_sym_235 d.degree (d.prod fun i n => m.z i ^ n) := fun d s x => by
    have : ∀ i, T.ev (s • x) (m.z i) = s.1 ^ 1 * T.ev x (m.z i) := fun i => m.aux_sym_7014 i s x
    simp only [Finsupp.prod, map_prod, map_pow, this, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_one]
    rfl
  have := congrArg (fun f => (T.aux_sym_9676 f).coeff n) h
  simp only [map_sum, map_smul, fun d => aux_eq_lem_15515 (g d), Polynomial.finsetSum_coeff, Polynomial.coeff_smul,
    Polynomial.coeff_monomial, map_zero, Polynomial.coeff_zero, smul_ite, smul_zero] at this
  rwa [Finset.sum_filter]
theorem aux_sym_4696 : IsField (AuxNs4571 ⊤ K) := ⟨exists_pair_ne _, mul_comm, fun {b} n => ⟨⟨b.1⁻¹, trivial, K.inv_mem b.2.2⟩,
  Subtype.ext (mul_inv_cancel₀ fun z => n (Subtype.ext z))⟩⟩
theorem aux_sym_3724 (h : aux_sym_9779 (AuxNs4571 ⊤ K) m.z) (f : FiniteDimensional ℚ K) : m.AuxNs111 K := ⟨f, fun _ u => h.aux_sym_294 aux_sym_4696 fun f v => (aux_sym_9845 _ f).1 (u v)⟩
theorem aux_sym_379 (a : aux_sym_4014) (u : a ∈ AuxNs4571 ⊤ K) : a ∈ AuxNs4571 V K ∨ a⁻¹ ∈ AuxNs4571 V K :=
  (V.mem_or_inv_mem a).imp (fun h => ⟨h, u.2⟩) fun h => ⟨h, K.inv_mem u.2⟩
theorem aux_sym_53 (h : aux_sym_9779 (AuxNs4571 ⊤ K) m.z) : ∃ S, LinearIndepOn aux_sym_4014 id S ∧ ∀ K', K ≤ K' → ∀ f, f ∈ m.A V K' ↔ f ∈ Submodule.span (T.aux_sym_2745 V K') S :=
  (aux_sym_2410 (O := AuxNs4571 V ⊤) (fun a => aux_sym_379 a ⟨trivial, trivial⟩) h aux_sym_4696 (hom m)).imp fun S u => ⟨u.1, fun K' l f =>
    (aux_sym_9845 _ f).trans ((u.2 (AuxNs4571 V K') (fun _ a => ⟨a.1.1, l a.2.2⟩) f).trans (aux_sym_4680 _ S f).symm)⟩
theorem aux_sym_6984 {r : ℕ} (π : Matrix (Fin r) m.κ ℤ) (a : Fin r) : (π.map (Int.cast : ℤ → T.R) *ᵥ m.z) a = ∑ i, π a i • m.z i :=
  Finset.sum_congr rfl fun _ _ => (zsmul_eq_mul _ _).symm
theorem poly_coeff_eq_zero_lem_13 {S : Type} [CommRing S] (a : S) (i : ℕ) :
    (Polynomial.X + Polynomial.C a).coeff (i + 1) = ((if i = 0 then 1 else 0 : ℤ) : S) := by
  rcases i <;> simp [Polynomial.coeff_X]
theorem aux_lem_5510 {a : ℕ} (l : 1 ≤ a) {f f' : T.R} (p : aux_sym_5458 m a f') (e : f + f' = 0) : AuxNs367 m a f := by
  refine ⟨Polynomial.X + Polynomial.C f', Polynomial.monic_X_add_C _, (Polynomial.natDegree_X_add_C _).trans_le l, fun i => ?_,
    by rwa [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]⟩
  rcases i with _ | i
  · rwa [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add]
  · have : aux_sym_1701 a ((if i = 0 then 1 else 0 : ℤ) : aux_sym_4014) := aux_lem_17504 (by rw [abs_le]; split_ifs <;> omega) l
    exact ⟨C _, mvpoly_lem_7 (σ := m.κ) this, by rw [poly_coeff_eq_zero_lem_13, aeval_C, map_intCast]⟩
theorem sum_of_card_lem_3 (o : aux_sym_6058 B) (n : card m.κ ≤ B) {c : m.κ → ℤ} (h : ∀ i, |c i| ≤ B) : AuxNs367 m (A 1 B) (∑ i, c i • m.z i) :=
  aux_lem_5510 m (AuxNs4961.aux_sym_2745 o (by omega)) (mvpoly_lem_32 (k := aux_sym_4014) o n m.z (c := fun i => -c i) fun i => (abs_neg _).trans_le (h i))
    (Finset.sum_add_distrib.symm.trans (Finset.sum_eq_zero fun i _ => by rw [neg_smul, add_neg_cancel]))

theorem aux_sym_1573 (val : ∀ K, ValuationRing (AuxNs4571 V K)) {r : ℕ} {x : Fin r → T.R} {y : T.R} (o : aux_sym_6058 B) (n : card m.κ ≤ B) (n' : r ≤ B)
    (aux_sym_6643 : ∀ o : Option _, ∃ c : m.κ → ℤ, (∀ i, |c i| ≤ B) ∧ o.elim y x = ∑ i, c i • m.z i) (aux_sym_9368 : AlgebraicIndependent aux_sym_4014 x)
    (hs : ∀ i, Polynomial.aeval y (minpoly (adjoin aux_sym_4014 (range x)) y).derivative * m.z i ∈ adjoin (adjoin aux_sym_4014 (range x)) {y})
    (q : Option m.κ → Polynomial (MvPolynomial (Fin r) aux_sym_4014)) (hq : ∀ o, (q o).Monic ∧ Irreducible (q o) ∧ (q o).natDegree ≤ B ∧
      (∀ i, AuxNs30 B ((q o).coeff i)) ∧ (q o).eval₂ (aeval x : _ →ₐ[aux_sym_4014] T.R) (o.elim y m.z) = 0)
    (aux_sym_7216 : aux_sym_9779 (AuxNs4571 ⊤ K) m.z) (l : A 9 B ≤ b) (al : ∀ c, aux_sym_1701 b c → c ∈ AuxNs4571 V K) (row : AuxNs2019 (AuxNs4571 V ⊤) b)
    (lin : ∀ P : MvPolynomial m.κ (AuxNs4571 V ⊤), AuxNs30 b (map (AuxNs4571 V ⊤).subtype P) → ∀ c ∈ adjoin aux_sym_4014 (range m.z),
      aeval m.z P * c ∈ adjoin (AuxNs4571 V ⊤) (range m.z) → ∃ c' ∈ adjoin (AuxNs4571 V ⊤) (range m.z), aeval m.z P * c' = aeval m.z P * c)
    {x₀ : T.X} (aux_sym_4076 : m.aux_sym_3628 V x₀) : (m.aux_sym_251 V ⊤).IsPrime ∧
      let A₀ := Subring.closure ((T.aux_sym_2745 V K : Set T.R) ∪ range x)
      (∀ i, IsIntegral A₀ (m.z i)) ∧ ∀ D : m.A V ⊤, D.1 = Polynomial.aeval y (minpoly A₀ y).derivative →
        D ∉ m.aux_sym_251 V ⊤ ∧ ∀ i, D.1 * m.z i ∈ adjoin A₀ {y} := by
  generalize hD : Polynomial.aeval y (minpoly (adjoin aux_sym_4014 (range x)) y).derivative = D at hs
  obtain ⟨aux_sym_1323, aux_sym_2212, aux_sym_10135, qs, aux_sym_4257⟩ := hq none
  obtain ⟨aux_sym_9620, hk, D1, aux_sym_1531, e2⟩ := aux_decl_78 aux_sym_9368 aux_sym_1323 aux_sym_2212 aux_sym_4257 hD.symm
  have aux_sym_10648 : card (Fin r) ≤ B := (Fintype.card_fin r).trans_le n'
  have no : card (Option (Fin r)) ≤ A 1 B := Fintype.card_option.trans_le (AuxNs4961.ad (j := 0) o aux_sym_10648 (AuxNs4961.aux_sym_2745 o (by omega)))
  have p1 := of_mvpoly_poly_lem_104 (AuxNs4961.aux_sym_7269 (j := 1) o) (AuxNs4961.aux_sym_151 (Polynomial.natDegree_derivative_le _ |>.trans (Nat.sub_le _ _) |>.trans aux_sym_10135)) (aux_lem_17191 o aux_sym_10648 aux_sym_10135 qs)
  rw [AuxNs4961.aux_eq_lem_6854] at p1
  have aux_sym_3055 : ∀ (O : Subring aux_sym_4014) (o : Option _), o.elim y x ∈ adjoin O (range m.z) := fun O o => (aux_sym_6643 o).elim fun c u =>
    u.2 ▸ sum_mem fun i _ => zsmul_mem (subset_adjoin (mem_range_self i)) _
  have D2 : ∀ O, AuxNs4571 V K ≤ O → D ∈ adjoin O (range fun o : Option _ => o.elim y x) := fun O u =>
    D1 ▸ aux_mem_lem_1392 _ fun d => u (al _ (aux_sym_8505 (p1.2 d) ((AuxNs4961.up le_rfl).trans l)))
  obtain ⟨n1, aux_sym_6544, aux_sym_1186⟩ := aux_sym_9531 (O := AuxNs4571 V K) aux_sym_9368 q (fun o => (hq o).1)
    (fun o i d => al _ (aux_sym_8505 (((hq o).2.2.2.1 i).2 d) ((AuxNs4961.aux_sym_151 le_rfl).trans l))) (fun o => (hq o).2.2.2.2) aux_sym_9620 hD.symm aux_sym_1531 aux_sym_379
    (fun i => aux_sym_7216.aux_decl_44 aux_sym_4696 (aux_sym_3055 _) (mul_mem (adjoin_le (range_subset_iff.2 (aux_sym_3055 _)) (D2 _ fun _ a => ⟨trivial, a.2⟩))
      (subset_adjoin (mem_range_self i))) (e2 _ (hs i))) _ (aux_sym_9845 _)
  have h_step_41827 : ∀ c, aux_sym_1701 b c → c ∈ AuxNs4571 V ⊤ := fun c u => ⟨(al c u).1, trivial⟩
  obtain ⟨ν, v1, v2, v3⟩ := mvpoly_ring_hom_eq_lem_12 (AuxNs4961.aux_sym_7269 (j := 1) o) no (of_mvpoly_poly_lem_104 o aux_sym_10135 qs) ((MulEquiv.irreducible_iff (optionEquivLeft aux_sym_4014 (Fin r)).symm).2 aux_sym_2212)
    (fun c u => h_step_41827 c (aux_sym_8505 u ((AuxNs4961.up le_rfl).trans l))) (AuxNs4961.aux_eq_lem_6854.trans_le l) row
  choose c c1 c2 using aux_sym_6643
  choose P aux_sym_918 aux_sym_3199 using fun a => mvpoly_lem_32 (k := aux_sym_4014) o n m.z (c1 a)
  have p2 := aux_sym_2248 (of_mvpoly_card_lem_2 (AuxNs4961.aux_sym_151 n) (AuxNs4961.up no) (AuxNs4961.aux_sym_2745 o (by omega)) (fun a => aux_sym_2248 (aux_sym_918 a) (AuxNs4961.up le_rfl)) p1) ((AuxNs4961.up (aux_sym_4865 o 2)).trans l)
  obtain ⟨Q, hQ⟩ := lift fun d => h_step_41827 _ (p2.2 d)
  have aux_sym_753 : aeval m.z Q = D := by
    rw [← aeval_eq_of_mvpoly_lem_45, hQ, aeval_bind₁, ← D1]
    exact congrArg (aeval · _) (funext fun a => ((c2 a).trans (aux_sym_3199 a)).symm)
  have aux_sym_5923 := aux_decl_305 (𝔪 := aux_sym_4537 V) aux_sym_1531 (aux_sym_753 ▸ lin Q (hQ ▸ p2))
  have n0 : (1 : T.R) ∉ aux_sym_4537 V • (adjoin (AuxNs4571 V ⊤) (range m.z)).toSubmodule := fun t => by
    obtain ⟨c, u, f, v, e⟩ := aux_sym_62 t
    have a : T.ev x₀ f ∈ V := (Subring.closure_le (t := V.toSubring.comap (T.ev x₀ : T.R →+* ℂ))).2 (by
      rintro _ (⟨c, u, rfl⟩ | ⟨i, rfl⟩)
      exacts [(congrArg (· ∈ V) ((T.ev x₀).commutes c)).mpr u.1, aux_sym_4076.1 i]) ((aux_sym_9845 _ f).2 v)
    have := congrArg (fun f => V.valuation (T.ev x₀ f)) (show 1 = c.1 • f from e)
    simp only [map_one, Algebra.smul_def, map_mul, AlgHom.commutes] at this
    exact (mul_lt_one_of_nonneg_of_lt_one_left zero_le (complex_iff_lem_67.1 u) ((V.valuation_le_one_iff _).2 a)).ne' this
  refine ⟨⟨fun t => n0 ((aux_sym_1381 m (a := 1)).1 (t.ge trivial)), fun {a a'} u => (aux_sym_9431 _ (fun f => ⟨fun e => v3 f ((hk _).1
    ((aeval_eq_of_mvpoly_lem_45 _ _ f).trans e)), fun e => (aeval_eq_of_mvpoly_lem_45 _ _ f).symm.trans ((hk _).2 (v1 ▸ map_dvd _ e))⟩) aux_lem_16099 v2 aux_sym_5923
    (D2 _ fun _ a => ⟨a.1, trivial⟩) (aux_sym_3055 _) (fun i => ?_) ((aux_sym_9845 _ _).1 a.2) ((aux_sym_9845 _ _).1 a'.2) ((aux_sym_1381 m).1 u)).imp
      (aux_sym_1381 m).2 (aux_sym_1381 m).2⟩, n1, fun D' d => ?_⟩
  · have u := aux_sym_1186 i
    generalize D * m.z i = f at u
    induction u using Algebra.adjoin_induction with
    | mem _ u => exact subset_adjoin ⟨none, u.symm⟩
    | algebraMap a =>
      exact (Subring.closure_le (t := (adjoin (AuxNs4571 V ⊤) _).toSubring)).2 (by
        rintro _ (⟨c, u, rfl⟩ | ⟨i, rfl⟩)
        exacts [(adjoin (AuxNs4571 V ⊤) _).algebraMap_mem ⟨c, u.1, trivial⟩, subset_adjoin (R := AuxNs4571 V ⊤) ⟨some i, rfl⟩]) a.2
    | add _ _ _ _ u v => exact add_mem u v
    | mul _ _ _ _ u v => exact mul_mem u v
  · rw [← aux_sym_6544] at d
    exact ⟨fun t => n0 (aux_sym_5923 1 (one_mem _) (by rw [mul_one, ← d]; exact (aux_sym_1381 m).1 t)), d ▸ aux_sym_1186⟩

theorem aux_sym_8622 {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {x : Fin (T.n + 1) → T.R} (hx : x = π.map (Int.cast : ℤ → T.R) *ᵥ m.z)
    (aux_sym_5436 : AlgebraicIndependent aux_sym_4014 x) (aux_sym_9616 : ∀ i, IsIntegral (adjoin aux_sym_4014 (range x)) (m.z i)) : ∃ D,
      T.aux_sym_235 ((minpoly (adjoin aux_sym_4014 (range x)) (∑ i, s i • m.z i)).natDegree - 1) D ∧ ∀ K V p, m.aux_sym_8606 V K π s p →
      ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), AuxNs64.aux_sym_6687 r → ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧ ∀ j b, aux_sym_9604 r j b → r.IsIntegralElem b →
        ∃ a : m.A V ⊤, T.aux_sym_235 ((minpoly (adjoin aux_sym_4014 (range x)) (∑ i, s i • m.z i)).natDegree - 1 + j) a.1 ∧ r D' * b = r a := by
  subst hx
  have := IsIntegrallyClosed.of_equiv aux_sym_5436.aevalEquiv.toRingEquiv
  have hD := aux_sym_2428.hom (π.map (Int.cast : ℤ → T.R) *ᵥ m.z) (fun i => aux_sym_2428.sum_lem_142 _ _ fun j _ => aux_sym_2428.aux_lem_7984 (π i j) (m.aux_sym_7014 j)) (∑ i, s i • m.z i)
    (aux_sym_2428.sum_lem_142 _ _ fun j _ => zsmul_eq_mul (m.z j) (s j) ▸ aux_sym_2428.aux_lem_7984 (s j) (m.aux_sym_7014 j)) (IsIntegral.sum _ fun i _ => (aux_sym_9616 i).zsmul _)
  refine ⟨_, hD, fun K V p g κ _ r hr => ?_⟩
  obtain ⟨D', a, a', c⟩ := aux_sym_2428.aux_sym_347 (π.map (Int.cast : ℤ → T.R) *ᵥ m.z)
    (fun i => sum_mem fun j _ => mul_mem (intCast_mem _ (π i j)) (m.aux_mem_lem_1810 V j))
    ⟨_, sum_mem fun i _ => zsmul_mem (m.aux_mem_lem_1810 V i) (s i)⟩ aux_sym_5436 _ (fun S c z => Subring.closure_le.2 (by
      rintro _ (⟨b, a, rfl⟩ | ⟨i, rfl⟩); exacts [c b a.1, z i])) g.aux_sym_9531.2.1 (IsIntegral.sum _ fun i _ => (g.aux_sym_9531.2.1 i).zsmul _)
    g.aux_sym_9531.2.2 r hr
  exact ⟨D', a, a', fun j b u v => (c b v).elim (eq_of_ring_hom_lem_33 m V r hr _ D' (a ▸ hD) j b u)⟩

theorem aux_sym_6046 (R : ℕ) (E : Finset T.R) (h : ∀ f ∈ E, AuxNs367 m R f) :
    ∃ A, aux_sym_3000.AuxNs34 m A ∧ (∀ f ∈ E, f ∈ T.aux_sym_35 A) ∧ A.relIndex m.Γ ∣ R.factorial ^ E.card := by
  classical
  choose Q aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620 using fun f : E => h f f.2
  have r : ∀ f a, a ∈ (Q f).roots.toFinset ↔ (Q f).eval a = 0 := fun f a =>
    Multiset.mem_toFinset.trans (Polynomial.mem_roots (aux_sym_1323 f).ne_zero)
  have fx : ∀ f (g : m.Γ) a, (Q f).eval a = 0 → (Q f).eval (T.ρ g a) = 0 := fun f g a u => by
    have e : (Q f).map (T.ρ g : T.R →+* T.R) = Q f := Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans
      ((m.full _).2 ((aux_sym_4257 f i).elim fun P u => aux_lem_16176.2 ⟨P, u.2.symm⟩) g g.2)
    have := Polynomial.eval₂_at_apply (p := Q f) (T.ρ g : T.R →+* T.R) a
    rwa [← Polynomial.eval_map, e, u, map_zero] at this
  let act : ∀ f, MulAction m.Γ (Q f).roots.toFinset := fun f =>
    { smul g a := ⟨T.ρ g a, (r f _).2 (fx f g _ ((r f _).1 a.2))⟩
      one_smul a := Subtype.ext (DFunLike.congr_fun (map_one T.ρ) a.1)
      mul_smul g g' a := Subtype.ext (aux_eq_lem_12397 g.1 g'.1 a.1) }
  let φ := Pi.monoidHom fun f => MulAction.toPermHom m.Γ (Q f).roots.toFinset
  have k : (φ.ker.map m.Γ.subtype).subgroupOf m.Γ = φ.ker := Subgroup.comap_map_eq_self_of_injective Subtype.val_injective _
  obtain ⟨C, c1, c2, aux_sym_10146⟩ : ∃ C ∈ T.Op, C ≤ m.Γ ∧ ∀ a ∈ Finset.univ.biUnion fun f => (Q f).roots.toFinset, a ∈ T.aux_sym_35 C := by
    generalize (Finset.univ.biUnion fun f => (Q f).roots.toFinset) = s
    induction s using Finset.induction_on with
    | empty => exact ⟨_, m.op.1, le_rfl, by simp⟩
    | insert a s _ ih =>
      obtain ⟨C, c1, c2, aux_sym_10146⟩ := ih
      obtain ⟨C', d1, d2⟩ := T.aux_sym_10587 a
      exact ⟨C ⊓ C', (T.up C c1).2.1 _ d1, inf_le_left.trans c2, (Finset.forall_mem_insert _ _ _).2
        ⟨fun g u => d2 g u.2, fun a v g u => aux_sym_10146 a v g u.1⟩⟩
  refine ⟨φ.ker.map m.Γ.subtype, ⟨(T.up C c1).1 _ fun g u => ⟨⟨g, c2 u⟩, funext fun f => Equiv.ext fun a => Subtype.ext
    (aux_sym_10146 a.1 (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ f, a.2⟩) g u), rfl⟩, Subgroup.map_subtype_le _, k.symm ▸ inferInstance⟩, ?_, ?_⟩
  · rintro f u _ ⟨g, v, rfl⟩
    exact congrArg Subtype.val (DFunLike.congr_fun (congrFun v ⟨f, u⟩) ⟨f, (r ⟨f, u⟩ f).2 (aux_sym_9620 ⟨f, u⟩)⟩)
  · rw [Subgroup.relIndex, k, Subgroup.index_ker, ← Fintype.card_coe E, ← Finset.card_univ, ← Finset.prod_const]
    refine (Subgroup.card_subgroup_dvd_card _).trans (Nat.card_pi.dvd.trans (Finset.prod_dvd_prod_of_dvd _ _ fun f _ => ?_))
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Nat.factorial_dvd_factorial ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (aux_sym_1492 f)))

theorem aux_sym_5807 : AuxNs4880 := fun _ m => aux_sym_6046 m

theorem aux_lem_31422 {F : ℕ → ℕ} (g : AuxStruct114 F) (aux_sym_9531 : auxDef_4192 F) (aux_sym_8516 : polyMatrixAevalDef F) (h_step_37154 : mvpolyPolyAlgHomDef_27 F) (flt : cardDef F) (aux_sym_401 : AuxNs3461 F) : auxDef_7853 (aux_sym_8270 F) := by
  classical
  intro T m R ms
  obtain ⟨π, x, s, ⟨x0, hx, aux_sym_9368, aux_sym_9616⟩, hs⟩ := aux_sym_8516 T m R ms.1
  obtain ⟨aux_sym_6806, -, ⟨x₀, r₀⟩, -⟩ := aux_sym_9531 T m R ms.1
  obtain ⟨o, n, -, n', -⟩ := id ms.1
  have ch := g.aux_sym_78 o
  have aux_sym_8675 : ∀ {a}, R ≤ a → aux_sym_6058 a := fun l => o.trans l
  replace n' : T.n + 1 ≤ F R := (AuxNs4961.ad (j := 0) o n' (AuxNs4961.aux_sym_2745 o (by omega))).trans g.aux_sym_7235
  have sf : ∀ {c : m.κ → ℤ}, (∀ i, |c i| ≤ F R) → AuxNs367 m (F (F R)) (∑ i, c i • m.z i) := fun h =>
    (sum_of_card_lem_3 m (aux_sym_8675 ch.2.1) (by omega) h).up g.aux_sym_7235
  choose q hq using fun a : Option m.κ => h_step_37154 T m (F (F R)) ms.1.up x (a.elim (∑ i, s i • m.z i) m.z)
    (fun b => by rw [hx, aux_sym_6984]; exact sf (x0 b)) aux_sym_9368 aux_sym_9616 (by
      rcases a with _ | i
      · exact sf fun i => (hs i).1
      · simpa [Pi.single_apply] using sf (c := Pi.single i 1) fun j => by
          rw [Pi.single_apply, abs_le]
          split_ifs <;> omega)
  obtain ⟨D, d1, d2⟩ := aux_sym_8622 m (s := s) hx aux_sym_9368 aux_sym_9616
  refine ⟨π, s, _, D, ?_, d1, fun b l => ?_⟩
  · have := (hq none).2.2.1
    have := (congrArg Polynomial.natDegree (aux_decl_78 (y := ∑ i, s i • m.z i) aux_sym_9368 (hq none).1 (hq none).2.1 (hq none).2.2.2.2 rfl).1).ge.trans
      Polynomial.natDegree_map_le
    omega
  have aux_sym_7216 : aux_sym_9779 (AuxNs4571 ⊤ (aux_sym_10787 b)) m.z := aux_sym_4711 aux_sym_6806 fun P u d => ⟨trivial, aux_mem_lem_1024 (aux_sym_4729.K.P.aux_sym_2284 (algebraMap aux_sym_4014 ℂ) (u.1.2 d))⟩
  refine ⟨aux_sym_3724 m aux_sym_7216 inferInstance, fun p hp t V v => ?_⟩
  have t' : F b < p := (g.aux_sym_4537 1).trans_lt t
  have := g.aux_sym_3 b
  suffices G : m.aux_sym_8606 V (aux_sym_10787 b) π s p from ⟨G, d2 _ V p G⟩
  obtain ⟨aux_sym_10448, gen, aux_sym_4369⟩ := AuxNs2607.aux_decl_173 g aux_sym_9531 flt ms p hp (show F (F (F R)) < p by omega) V v (aux_sym_10787 b) (aux_le_lem_9066 (show F (F R) ≤ b by omega))
  have ok := AuxNs2607.aux_decl_7 flt (b := F (F (F (F R)))) (aux_sym_8675 (by omega)) (g.aux_sym_3 _) p hp (by omega) V v
  obtain ⟨ν, _, γ, c, u, e⟩ := AuxNs2607.aux_sym_1281 (b := F R) fun P : MvPolynomial m.κ aux_sym_4014 => aeval m.z P = 0
  rw [← aux_sym_6806] at e
  replace c : 1 + card ν ≤ F (F R) := (AuxNs4961.ad (aux_sym_8675 ch.2.1) (AuxNs4961.aux_sym_2745 (aux_sym_8675 ch.2.1) (by omega)) (c.trans (AuxNs4961.aux_sym_9569 (aux_sym_8675 ch.2.1)
    (AuxNs4961.ad (j := 0) (aux_sym_8675 ch.2.1) le_rfl (AuxNs4961.aux_sym_2745 (aux_sym_8675 ch.2.1) (by omega))) (AuxNs4961.aux_sym_151 (by omega))))).trans g.aux_sym_7235
  choose γ' e' using fun l => lift fun a => (ok ⊤ le_top).al _ (aux_sym_8505 ((u l).1.2 a) (by omega))
  have aux_sym_4076 := r₀.aux_sym_283 p hp (by omega) V v
  have z : ((F R : ℕ) : ℤ) ≤ F (F (F R)) := by omega
  obtain ⟨p1, p2⟩ := aux_sym_1573 m (fun _ => AuxNs2607.val) (B := F (F (F R))) (aux_sym_8675 (by omega)) (by omega) (by omega)
    (Option.rec ⟨s, fun i => (hs i).1.trans z, rfl⟩ fun a => ⟨π a, fun i => (x0 a i).trans z, (congrFun hx a).trans (aux_sym_6984 m π a)⟩)
    aux_sym_9368 (fun i => (hs i).2) q hq aux_sym_7216 (g.le _) (ok _ aux_le_lem_9066).al
    (fun σ ν _ _ M a b c x d e => ((ok ⊤ le_top).flt σ Unit ν (fun _ => M) a b (fun _ => c) x (fun _ => d) fun _ => e).imp
      fun _ h => h ())
    (fun P u' c' a w => by
      obtain ⟨y, aux_sym_2778, y2⟩ := (ok ⊤ le_top).aux_sym_378 (by omega) (fun l => (e' l).symm ▸ aux_sym_2248 (u l).1 (by omega)) ((funext e').symm ▸ e)
        (μ := Unit) (ρ := Unit) (fun _ _ => P) (by rw [Fintype.card_unit, one_mul]; omega) (by omega) (fun _ _ => u')
        (x := fun _ => c') (fun _ => a) fun _ => by simpa using w
      exact ⟨y (), aux_sym_2778 (), by simpa using y2 ()⟩) aux_sym_4076
  subst hx
  exact ⟨⟨v, ((aux_sym_401 b (aux_sym_8675 (by omega))).1 p hp t' V v v).1⟩, p1, aux_sym_10448, gen, ⟨x₀, aux_sym_4076⟩, aux_sym_4369, aux_sym_53 m aux_sym_7216, aux_sym_9368, p2⟩
end aux_sym_4729.M.AuxNs757
