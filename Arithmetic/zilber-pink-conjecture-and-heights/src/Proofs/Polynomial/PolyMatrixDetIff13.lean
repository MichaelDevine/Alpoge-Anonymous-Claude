import Proofs.Derivation.DerivationMvpolyPolyEq40
import Proofs.NumberField.NumberFieldMvpolyMatrix121

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.aux_sym_7296
open Matrix aux_sym_6671.AuxNs6498 aux_sym_1752 IsLocalRing
open aux_sym_7961 (auxDef_13077)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {W : aux_sym_1752 D C s K} {l N p M : ℕ} {H : aux_sym_7836.AuxNs4060 s.N l} {v : aux_sym_360 p}
  {y y' : aux_sym_3583 D.n ℝ} {a b : W.F}
theorem aux_lem_823 {z z' : v.V} : residue v.V z = residue v.V z' ↔ v.V.valuation (z - z' : ℂ) < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, v.V.valuation_lt_one_iff]; rfl
theorem aux_eq_zero_lem_548 : residue v.V p = 0 := (residue_eq_zero_iff _).2 ((v.V.valuation_lt_one_iff _).2 v.lt)
variable (W v) in
def aux_sym_7106 (m : y ∈ D.X) (m' : y' ∈ D.X) : Subring W.F where
  carrier := {a | ∃ z z' : v.V, W.aux_sym_9184 y a z ∧ W.aux_sym_9184 y' a z' ∧ residue v.V z = residue v.V z'}
  one_mem' := ⟨1, 1, aux_sym_3901 m, aux_sym_3901 m', rfl⟩
  zero_mem' := ⟨0, 0, aux_lem_19101 m, aux_lem_19101 m', rfl⟩
  neg_mem' := fun ⟨z, z', a, b, c⟩ => ⟨-z, -z', a.aux_sym_191, b.aux_sym_191, by rw [map_neg, map_neg, c]⟩
  mul_mem' := fun ⟨z, z', a, b, c⟩ ⟨w, w', a', b', c'⟩ => ⟨z * w, z' * w', a.mul a', b.mul b', by rw [map_mul, map_mul, c, c']⟩
  add_mem' := fun ⟨z, z', a, b, c⟩ ⟨w, w', a', b', c'⟩ => ⟨z + w, z' + w', a.add a', b.add b', by rw [map_add, map_add, c, c']⟩
theorem aux_lem_21902 {F : Type} [Field F] {U : Subring F} {x : F} (i : IsIntegral U x) (m : x⁻¹ ∈ U) : x ∈ U := by
  rcases eq_or_ne x 0 with rfl | x0
  · exact zero_mem _
  obtain ⟨f, aux_sym_1403, z⟩ := i
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, aux_sym_1403.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_neg_eq] at z
  refine (congrArg (· ∈ U) (mul_right_cancel₀ (pow_ne_zero f.natDegree x0) ?_)).mpr (neg_mem (sum_mem (t := Finset.range f.natDegree)
    fun i _ => mul_mem (f.coeff i).2 (pow_mem m (f.natDegree - (i + 1)))))
  rw [neg_mul, Finset.sum_mul]
  refine (congrArg (x * ·) z.symm).trans ?_
  beta_reduce
  rw [mul_neg, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i a => ?_)
  rw [inv_pow, pow_sub₀ _ x0 (Finset.mem_range.1 a), mul_inv, inv_inv, mul_assoc, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ x0),
    one_mul, pow_succ', mul_left_comm]
  rfl
variable (A : W.AuxNs5052 H N) {m : y ∈ D.X} {m' : y' ∈ D.X}
include A
theorem aux_lem_28899 (h : a ∈ aux_sym_7106 W v m m') (n : a ≠ 0) (i : a⁻¹ ∈ W.aux_sym_5849 y v.V.toSubring) : a⁻¹ ∈ aux_sym_7106 W v m m' := by
  obtain ⟨z, z', e, e', c⟩ := h
  obtain ⟨w, u, f⟩ := (aux_iff_lem_1181 m).1 i
  have o : z * ⟨w, u⟩ = 1 := Subtype.ext ((e.mul f).aux_lem_361 ((mul_inv_cancel₀ n).symm ▸ aux_sym_3901 m))
  have r := (residue_ne_zero_iff_isUnit z).2 (.of_mul_eq_one _ o)
  obtain ⟨w', o'⟩ := ((residue_ne_zero_iff_isUnit z').1 (c ▸ r)).exists_right_inv
  have o₁ : (z' : ℂ) * w' = 1 := congrArg Subtype.val o'
  exact ⟨⟨w, u⟩, w', f, eq_inv_of_mul_eq_one_right o₁ ▸ A.aux_decl_130 e' (left_ne_zero_of_mul_eq_one o₁),
    mul_left_cancel₀ r (by rw [← map_mul, o, c, ← map_mul, o'])⟩
theorem aux_le_lem_7293 : aux_sym_2745 W.F v.V.toSubring ≤ aux_sym_7106 W v m m' := aux_le_lem_7038 fun c u => ⟨⟨_, u⟩, ⟨_, u⟩, A.aux_lem_23390 m c, A.aux_lem_23390 m' c, rfl⟩
theorem le_of_ring_hom_lem_10 (V : W.AuxNs635 N v) {j S} (L : W.aux_decl_14 v.V M j S) {ε : S →+* v.V} (t : W.aux_sym_3628 y (aux_sym_5049 v ε)) (h : aux_sym_5458 v C M 0 y y') :
    S ≤ aux_sym_7106 W v m m' := by
  obtain ⟨i, c, c', q⟩ := h
  obtain ⟨lv, sl, h, h1, h0, h2, h3⟩ := L.aux_sym_10587
  have c₀ := A.aux_sym_78 (ε := ε.comp (Subring.inclusion L.le)) (t.aux_sym_81 L.le)
  have aux_sym_2279 := ((A.reg y m i).1 c.2.1).1
  have k : W.B v.V.toSubring M i ≤ aux_sym_7106 W v m m' := fun b u => by
    obtain ⟨g, g1, g2⟩ := V.aux_sym_2759 M i lv b u
    refine ⟨⟨_, g1.1 y c⟩, ⟨_, g1.1 y' c'⟩, g2 y m c.2.1, g2 y' m' c'.2.1, aux_lem_823.2 (q g (by simpa using g1) fun γ w x n z => ?_)⟩
    have e := A.aux_lem_15300 w.1 u.1 (g2 x n z)
    have f := (((A.val 1 _ (aux_lem_11085 w.1) i i).2 x n).2 z).1
    rw [A.aux_eq_lem_7232 (aux_sym_10111 lv.2 w.1), div_self aux_sym_2279, aux_eq_lem_2869] at f
    exact (g2 _ e.1 fun o => by simpa [o] using f.aux_lem_361 (aux_sym_3901 n)).aux_lem_361 e
  have fb := A.aux_le_lem_7838 lv.2 (aux_mem_lem_1974 (O := v.V.toSubring) (i := i) (W.i j))
  have aux_sym_1305 : W.f i (W.i j) ≠ 0 := div_ne_zero (A.aux_sym_1398 j) aux_sym_2279
  have k₀ : W.B v.V.toSubring M (W.i j) ≤ aux_sym_7106 W v m m' := fun b u => aux_le_lem_1628 fb aux_sym_1305 k (aux_lem_28899 A (k fb) aux_sym_1305 ((aux_iff_lem_1181 m).2
    ⟨_, c₀.2.2.1 i, (congrArg (W.aux_sym_9184 y · _) (inv_div (W.ζ 1 (W.i j)) (W.ζ 1 i))).mpr (A.aux_lem_22957 m c₀.2.1 i)⟩)) ((aux_sym_7737 u.2 i).imp fun n w => ⟨mul_mem (pow_mem fb.1 n) u.1, w⟩)
  have hb : h ∈ W.B v.V.toSubring M (W.i j) := ⟨h1, (h3 1 (one_mem _)).elim fun n w => .of_pow n.succ_pos (mul_one (h ^ (n + 1)) ▸ w :)⟩
  have aux_sym_2124 : aux_sym_7106 W v m m' ≤ W.aux_sym_5849 y v.V.toSubring := fun _ ⟨z, _, e, _⟩ => (aux_iff_lem_1181 m).2 ⟨_, z.2, e⟩
  exact fun b u => aux_le_lem_1628 hb h0 k₀ (aux_lem_28899 A (k₀ hb) h0 (aux_lem_21902 (aux_lem_3233 (sup_le (fun x w => (aux_iff_lem_1181 m).2 ⟨_, (ε ⟨x, w⟩).2, t ⟨x, w⟩⟩)
    ((aux_le_lem_7293 A).trans aux_sym_2124)) h2) ((inv_inv h).symm ▸ aux_sym_2124 (k₀ hb)))) ((h3 b u).elim fun n w => ⟨_, mul_mem (pow_mem h1 _) (sl u), w⟩)
theorem aux_lem_4952 (V : W.AuxNs635 N v) {j S} (L : W.aux_decl_14 v.V M j S) (c : M.Coprime p) (h : S ≤ aux_sym_7106 W v m m') : aux_sym_5458 v C M 0 y y' := by
  have k := sup_le (L.le.trans h) (L.full.trans (sup_le h (aux_le_lem_7293 A)))
  choose z z' e e' q using k
  obtain ⟨ε, t⟩ := ring_hom_exists_lem v fun x w => ⟨_, (z w).2, e w⟩
  obtain ⟨ε', t'⟩ := ring_hom_exists_lem v fun x w => ⟨_, (z' w).2, e' w⟩
  refine ⟨_, A.aux_sym_78 (ε := ε.comp (Subring.inclusion le_sup_left)) (t.aux_sym_81 _), A.aux_sym_78 (ε := ε'.comp (Subring.inclusion le_sup_left)) (t'.aux_sym_81 _),
    fun f u _ => ?_⟩
  obtain ⟨n, a, b, w⟩ := V.aux_sym_3268 M j f L.aux_sym_10587.1 c (by simpa using u)
  have := aux_lem_823.1 (show residue v.V (∑ i, a i * ε (b i)) = residue v.V (∑ i, a i * ε' (b i)) by
    simp only [map_sum, map_mul, fun x => show ε x = z x.2 from Subtype.ext ((t x).aux_lem_361 (e x.2)),
      fun x => show ε' x = z' x.2 from Subtype.ext ((t' x).aux_lem_361 (e' x.2)), q])
  rw [w y _ t, w y' _ t']
  simpa using this
omit A

theorem aux_sym_1018 (de : auxDef_13631) (aux_sym_3994 : matrixRingHomDef_5) (cl : auxDef_13510) (he : powerSeriesRingHomComplexDef) (pt : AuxNs189) (co : auxDef_13077) : ringHomDef_87 := by
  intro D C s K W l H N A p _ v V M R _ δ R' _ ι c
  obtain ⟨-, _, -, aux_sym_4369, ex, aux_sym_3501, un⟩ := (cl p _ _ _ Fact.out δ.aux_sym_8744).2 _ ι c
  obtain ⟨d, a₀, b⟩ := aux_sym_363 δ de co A
  choose d' hd using fun i => aux_sym_3501 (d i)
  have dt : ∀ i j, d' i (ι (δ.φ ((W.P δ.j).t j))) = if i = j then 1 else 0 := fun i j =>
    (hd i _).trans ((congrArg ι (b.du.1 i j)).trans (by simp [apply_ite ι]))
  have cn := fun i => (b.cn ι (d' i) (ι ∘ a₀ i)).2 (by simp only [dt]; simp)
  obtain ⟨-, aux_sym_5336, aux_sym_5555⟩ := co s _ _ _ _ (A.aux_sym_4369 δ.j).2.1 (aux_lem_27144 (ι.comp δ.φ) (A.aux_sym_4369 δ.j).2.2.1) _ (aux_lem_29650 ι δ.iso.1)
  have aux_sym_838 := fun ε => (pt D C s K W l H N A δ.j).2.2 v.V M δ.S ε δ.aux_sym_8942
  have hs := c.2.1.toIsHausdorff
  refine ⟨⟨R', c.2.1, c.1, _, aux_sym_4369, d', dt, _, fun i j => congrFun (aux_sym_5336 _ _ _ _ (cn i) (cn j) fun r => sub_eq_zero.1 (DFunLike.congr_fun
      (un R' (((d' i).toLinearMap ∘ₗ (d' j).toLinearMap - (d' j).toLinearMap ∘ₗ (d' i).toLinearMap).toAddMonoidHom) hs fun r => by
        simp [hd, b.du.2 i j]) r)), aux_sym_5555 d' _ cn
      ((congrArg (fun m : aux_sym_5046 s.m R' => IsUnit m.det) (Matrix.ext dt : (of fun i j => d' i (ι (δ.φ ((W.P δ.j).t j)))) = 1)).mpr (by simp)),
    fun x y E => δ.aux_sym_6738 (x.comp ι) y ∧ E = δ.g.map (aux_sym_5049 v (x.comp ι)) * W.E δ.j y, fun x x' y E ⟨t, _⟩ e => ?_, ?_, ?_⟩,
    .refl _, c, fun i => ⟨rfl, cn i⟩, fun _ _ _ => Iff.rfl⟩
  · haveI := (aux_sym_5049 v x).charZero
    haveI : CharZero W.F := algebraRat.charZero _
    refine ((aux_sym_838 _).1 fun r z u => (congrArg Subtype.val (e _ fun i => aux_sym_1285 _ ?_)).trans ((t r).aux_lem_361 (u ▸ A.aux_lem_23390 t.aux_sym_208 z))).imp
      fun y' t' => ⟨_, t', rfl⟩
    exact ((isAlgebraic_algHom_iff δ.S.subtype.toIntAlgHom δ.S.subtype_injective).1 (u ▸ (((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2
      (Algebra.IsAlgebraic.isAlgebraic z)).algHom (algebraMap aux_sym_4014 W.F).toIntAlgHom) :)).algHom (ι.comp δ.lam).toIntAlgHom
  · rintro x y _ ⟨t, rfl⟩
    obtain ⟨-, f1, f2⟩ := A.fr δ.j y ((aux_sym_5049 v (x.comp ι)).comp δ.φ) fun r => t ⟨r, δ.aux_sym_8942.le r.2⟩
    refine ⟨⟨_, A.aux_sym_78 (ε := (x.comp ι).comp δ.φ) (t.aux_sym_81 δ.aux_sym_8942.le)⟩, (f1 _ (aux_lem_110 (aux_sym_5049 v (x.comp ι)) δ.iso)).1, fun y' E' => ⟨fun ⟨t', e⟩ =>
      (((aux_sym_838 _).2 y y' t).1 t').imp fun γ u => ⟨u.1, u.2, by rw [e, u.2, Matrix.mul_assoc, f2 γ (aux_sym_10111 δ.aux_sym_8942.aux_sym_10587.1.2 u.1)]⟩,
      fun ⟨γ, u, e, e'⟩ => ⟨((aux_sym_838 _).2 y y' t).2 ⟨γ, u, e⟩, ?_⟩⟩⟩
    rw [← f2 γ (aux_sym_10111 δ.aux_sym_8942.aux_sym_10587.1.2 u), ← e, ← Matrix.mul_assoc] at e'
    have := congrArg (· * γ⁻¹.1.map (Int.cast : ℤ → ℂ)) e'
    simpa only [Matrix.mul_assoc, show γ.1.map (Int.cast : ℤ → ℂ) * γ⁻¹.1.map Int.cast = 1 from (L.aux_eq_lem_10532 γ).1, Matrix.mul_one]
      using this
  · rintro x y _ ⟨t, -⟩ y'
    refine ⟨fun h => ?_, fun ⟨x', ⟨⟨_, t', _⟩, q⟩, _⟩ => aux_lem_4952 A (m := t.aux_sym_208) (m' := t'.aux_sym_208) V δ.aux_sym_8942 δ.aux_sym_1175 fun r u =>
      ⟨_, _, t ⟨r, u⟩, t' ⟨r, u⟩, aux_lem_823.2 (q _)⟩⟩
    choose z z' e e' q using le_of_ring_hom_lem_10 A (m := t.aux_sym_208) (m' := h.choose_spec.2.1.1) V δ.aux_sym_8942 (ε := (x.comp ι).comp δ.lam) t h
    obtain ⟨ε, t'⟩ := ring_hom_exists_lem v fun x w => ⟨_, (z' w).2, e' w⟩
    obtain ⟨x₀, ⟨rfl, r⟩, u⟩ := (he _ _ _ (AuxStruct249.aux_sym_4369 aux_sym_3994 A δ).2.1).1 v.V ε ((residue v.V).comp (x.comp ι)) (RingHom.ext fun r =>
      (congrArg _ (Subtype.ext ((t r).aux_lem_361 (e r.2)))).trans ((q r.2).trans (congrArg _ (Subtype.ext ((e' r.2).aux_lem_361 (t' r))))))
    obtain ⟨x', rfl, u'⟩ := ex _ x₀ V.pr.2.2.1
    refine ⟨x', ⟨⟨_, t', rfl⟩, fun f => aux_lem_823.1 ?_⟩, fun x'' ⟨⟨_, t'', _⟩, q⟩ => u' _ (u _ ⟨RingHom.ext fun r =>
      Subtype.ext ((t'' r).aux_lem_361 (t' r)), RingHom.ext fun r => (aux_lem_823.2 (q _)).symm⟩)⟩
    obtain ⟨f₀, w, o⟩ := c.2.2.1 f
    rw [eq_add_of_sub_eq o]
    simp only [map_add, map_mul, map_natCast x, map_natCast x', aux_eq_zero_lem_548, zero_mul]
    exact congrArg _ (DFunLike.congr_fun r f₀).symm

end aux_sym_6671.aux_sym_2206.aux_sym_7296
