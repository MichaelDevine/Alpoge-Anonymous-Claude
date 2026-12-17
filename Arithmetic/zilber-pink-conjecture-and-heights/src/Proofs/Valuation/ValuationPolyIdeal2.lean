import Proofs.Valuation.ValuationPolyIdeal

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9823
open MvPowerSeries IsLocalRing aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs64 aux_sym_6671.AuxNs64.P aux_sym_6671.aux_sym_3000
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext
open aux_sym_6570 (aux_sym_10649 aux_sym_8003)
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {p j : ℕ} {e f : T.R} {w : ValuationSubring T.Ω} {A : Subgroup T.G}
  {g β γ η η' : T.G} {s t : ℂˣ} {Φ Φ' : aux_sym_5908 T} {x y : T.X} {I I' : aux_sym_6119 m} {τ τ' : aux_sym_2678 T}

theorem aux_lem_16146 {σ : Type} {F : MvPowerSeries σ ℂ} (h : V.valuation (constantCoeff F) = 1) : ¬ aux_sym_10453 V F := fun k => (k 0).ne h
theorem aux_eq_lem_3178 (W : aux_sym_7418 m V τ w) (h : aux_sym_4592 V (τ f)) (u : V.valuation (constantCoeff (τ f)) = 1) : w.valuation (T.ι f) = 1 :=
  aux_decl_215 (W.2 f h).1 fun k => aux_lem_16146 u ((W.2 f h).2.1 k)
theorem aux_lem_9251 (Ψ : T.R →ₐ[aux_sym_4014] AuxNs30 T ℂ) (h : ∀ i, aux_sym_4592 V (Ψ (m.z i))) (a : f ∈ m.A V ⊤) : aux_sym_4592 V (Ψ f) := aux_iff_lem_1414.2 (m.aux_sym_4136
  (S := (aux_sym_10610 V _).comap (Ψ : T.R →+* AuxNs30 T ℂ)) (fun c k => show Ψ _ ∈ aux_sym_10610 V _ by rw [AlgHom.commutes]; exact aux_iff_lem_1414.1 (complex_lem_29 k))
    (fun i => aux_iff_lem_1414.1 (h i)) a)
theorem aux_lem_13223 (aux_sym_9412 : auxDef_3965) (G : AuxStruct77 m V p) (c : auxDef_1495 m V x I τ) : ∃ w, aux_sym_7418 m V τ w ∧ ∀ f f' u, aux_sym_4592 V (u * τ f) → aux_sym_4592 V (u * τ f') →
    ¬ aux_sym_10453 V (u * τ f') → (w.valuation (T.ι f / T.ι f') < 1 ↔ aux_sym_10453 V (u * τ f)) := by
  replace aux_sym_9412 := (aux_sym_9412 T m V p G x).2 I τ c
  have ⟨_, _, _, _, K⟩ := G.2
  have := NoZeroDivisors.to_isDomain (AuxNs30 T (ResidueField V))
  have := NoZeroDivisors.to_isDomain (AuxNs30 T ℂ)
  have : Algebra.IsIntegral (m.A ⊤ ⊤) T.R := ⟨m.aux_lem_5776⟩
  have i : Function.Injective τ := (RingHom.injective_iff_ker_eq_bot (τ : T.R →+* AuxNs30 T ℂ)).2
    (Ideal.eq_bot_of_comap_eq_bot (R := m.A ⊤ ⊤) (eq_bot_iff.2 fun a h => by
      obtain ⟨b, d, k, l⟩ := K.aux_decl_22 (m.aux_mem_lem_2490 a.2)
      have : τ (b • d.1) = 0 := l ▸ h
      rw [map_smul, smul_eq_zero] at this
      exact Subtype.ext (l.trans (by rw [this.resolve_right fun z => k ((aux_sym_9412 d).2.1 (z ▸ aux_lem_18898)), zero_smul]; rfl))))
  let a := algebraMap (AuxNs30 T ℂ) (FractionRing (AuxNs30 T ℂ))
  have i' : Function.Injective a := IsFractionRing.injective _ _
  have := RingHom.ker_isPrime (ringHomCoeffDef (σ := Fin (T.n + 1)) V)
  obtain ⟨W, k⟩ := AuxNs462.T.aux_sym_195 (f := a.comp (aux_sym_10610 V _).subtype) (i'.comp Subtype.val_injective) (RingHom.ker (ringHomCoeffDef V))
  replace k : ∀ F, aux_sym_4592 V F → a F ∈ W ∧ (W.valuation (a F) < 1 ↔ aux_sym_10453 V F) := fun F h =>
    (k ⟨F, aux_iff_lem_1414.1 h⟩).imp_right fun e => e.trans (aux_sym_8780 _).symm
  let l : T.Ω →+* _ := IsFractionRing.lift (g := a.comp (τ : T.R →+* AuxNs30 T ℂ)) (i'.comp i)
  have e : ∀ f, l (T.ι f) = a (τ f) := IsFractionRing.lift_algebraMap _
  have r : ∀ f, aux_sym_4592 V (τ f) → T.ι f ∈ W.comap l ∧ ((W.comap l).valuation (T.ι f) < 1 ↔ aux_sym_10453 V (τ f)) := fun f h => by
    rw [AuxNs462.T.comap_iff_of_ring_hom_lem_10, ValuationSubring.mem_comap, e]; exact k _ h
  refine ⟨W.comap l, ⟨fun b => (r _ (aux_sym_9412 b).1).imp_right fun e => e.trans (aux_sym_9412 b).2, r⟩, fun f f' u h h' n => ?_⟩
  rw [AuxNs462.T.comap_iff_of_ring_hom_lem_10, map_div₀, e, e, ← mul_div_mul_left _ _ ((map_ne_zero_iff a i').2 fun z : u = 0 => n (by simpa [z] using aux_lem_18898)),
    ← map_mul, ← map_mul, map_div₀, aux_decl_215 (k _ h').1 (mt (k _ h').2.1 n), div_one]
  exact (k _ h).2
theorem aux_lem_19178 (G : AuxStruct77 m V p) (b : aux_sym_5800 s g Φ) (k : ∀ f, constantCoeff (τ f) = T.ev x f) {μ : AuxNs30 T ℂ} (u : constantCoeff μ = t)
    (c : auxDef_1495 m V (t • s • g • x) I' τ') (d : T.aux_sym_235 j f) (h : aux_sym_4592 V (τ' f)) : ((∀ i, aux_sym_4592 V (τ (Φ (m.z i)) * μ)) → aux_sym_4592 V (τ (Φ f) * μ ^ j)) ∧
      ((∀ i, τ (Φ (m.z i)) * μ ∈ aux_sym_6401 V _) → τ (Φ f) * μ ^ j ∈ aux_sym_6401 V _) := by
  let ψ : T.R →+* AuxNs30 T ℂ := τ.comp (Φ : T.R →ₐ[aux_sym_4014] T.R)
  let σ : T.R →ₐ[aux_sym_4014] AuxNs30 T ℂ := { aux_sym_8248 ψ μ with commutes' := fun a => (eq_of_ring_hom_lem_186 ψ μ (alg_hom_lem_50 a)).trans (by simp [ψ]) }
  have e : ∀ f, constantCoeff (σ f) = T.ev (t • s • g • x) f := fun f => (Polynomial.hom_eval₂ _ ψ constantCoeff μ).trans (by
    rw [u, show constantCoeff.comp ψ = (T.ev (s • g • x) : T.R →+* ℂ) from RingHom.ext fun f => (k _).trans (b x f)]; exact ring_hom_complex_eq_lem_5 f _ t)
  obtain ⟨k, ⟨a, l, v⟩, r⟩ := c
  have z : ∀ i, σ (m.z i) = τ (Φ (m.z i)) * μ := fun i => (eq_of_ring_hom_lem_186 ψ μ (m.aux_sym_7014 i)).trans (by rw [pow_one]; rfl)
  rw [show τ (Φ f) * μ ^ j = _ from (eq_of_ring_hom_lem_186 ψ μ d).symm.trans (aux_sym_60 T m V p G a l _ I' τ' (aux_sym_8036 v).1 r _ σ e f)]
  have q := hasSubst_of_constantCoeff_zero (a := fun b => σ (m.z (I' b)) - C (T.ev (t • s • g • x) (m.z (I' b)))) fun b => by simp [e]
  exact ⟨fun y => (of_complex_lem_908 q fun i => aux_lem_3276 (z _ ▸ y _) (complex_lem_29 (k.1 _))).1 h,
    fun y => mem_of_complex_lem_48 q (fun i => sub_mem (z _ ▸ y _) (mem_of_complex_lem_74 (k.1 _))) h⟩
theorem aux_eq_lem_14426 (b : aux_sym_5800 s g Φ) (b' : aux_sym_5800 s β Φ') (l : β * γ * g⁻¹ ∈ m.Γ) (i : m.κ) : T.ρ γ (Φ (m.z i)) = Φ' (m.z i) := aux_eq_lem_11073 fun x => by
  rw [aux_eq_lem_303, b, b', ← aux_lem_2589 (m.aux_sym_961 i) l]; simp only [T.aux_sym_1126, mul_smul, inv_smul_smul, smul_inv_smul]
theorem trans (ge : aux_sym_8992) (aux_sym_9412 : auxDef_3965) (G : AuxStruct77 m V p) (b : aux_sym_5800 s g Φ) (b' : aux_sym_5800 s β Φ') (q : β * η = η' * g) (k : aux_sym_7328 m V (.zpowers η))
    (k' : aux_sym_7328 m V (.zpowers η')) (c : auxDef_1495 m V x I τ) (c' : auxDef_1495 m V (η • x) I' τ') (o : m.aux_sym_3628 V (s • g • x)) (W : aux_sym_7418 m V τ w)
    (h : ∀ i, aux_sym_4592 V (τ' (Φ' (m.z i))) ∧ ∀ l, aux_sym_10453 V (τ' (aux_decl_314 p Φ' i l))) :
    (∀ i, aux_sym_4592 V (τ (Φ (m.z i)))) ∧ AuxNs2423 m V p Φ w ∧ aux_sym_2950 m V p Φ' (aux_sym_6869 (T.ρ η⁻¹) w) := by
  replace k := k _ (inv_mem (Subgroup.mem_zpowers η))
  replace k' := k' _ (Subgroup.mem_zpowers η')
  have a := aux_decl_49 G (aux_lem_21190 η) c.2.2.1 ((one_smul ℂˣ (η • x)).symm ▸ c') (k.2 x I τ c)
  let Θ := Φ'.trans (T.ρ η⁻¹)
  have hΘ : ∀ f, T.ρ η⁻¹ (Φ' f) = Θ f := fun _ => rfl
  have θ : aux_sym_5800 s (η' * g) Θ := fun y f => by rw [← q, AlgEquiv.trans_apply, aux_eq_lem_303, b', inv_inv, mul_smul]
  have e : ∀ f, Θ (T.ρ η' f) = Φ f := fun f => aux_eq_lem_11073 fun y => by rw [θ, b, mul_smul, ← T.aux_sym_1126, T.aux_sym_2867]
  have o : m.aux_sym_3628 V (s • (η' * g) • x) := by rw [mul_smul, ← T.aux_sym_1126]; exact (k'.1.2 _).2 o
  have a1 : ∀ i, aux_sym_4592 V (τ (Θ (m.z i))) := fun i => (a _).1 (h i).1
  have a2 := fun i l => (a _).2 ((h i).2 l)
  have t1 : ∀ f, constantCoeff (τ (Θ f)) = _ := fun f => (c.2.2.1 _).trans (θ x f)
  have t2 : ∀ f, constantCoeff (τ (T.ρ η⁻¹ f)) = T.ev (η • x) f := fun f => (c.2.2.1 _).trans (by rw [aux_eq_lem_303, inv_inv])
  obtain ⟨i, u⟩ := aux_eq_lem_5564 o
  have F : aux_sym_2950 m V p Φ' (aux_sym_6869 (T.ρ η⁻¹) w) := ⟨aux_lem_26112 G k.1 W.1, fun i => aux_iff_lem_1353.2 (W.2 _ (a1 i)).1, ⟨i, aux_decl_215 (aux_iff_lem_1353.2 (W.2 _ (a1 i)).1) fun z =>
    (aux_iff_lem_1143.1 z).ne (aux_eq_lem_3178 W (a1 i) (t1 _ ▸ u))⟩, fun i l => aux_iff_lem_1143.2 ((W.2 _ (aux_lem_32659 (a2 i l))).2.2 (a2 i l))⟩
  have gb : m.AuxNs417 V (aux_sym_6869 Φ w) := fun r => by
    simpa only [aux_iff_lem_1353, aux_iff_lem_1143, hΘ, e] using aux_lem_26112 G k'.1 (F.aux_sym_374 ge aux_sym_9412 G b').2.1 r
  simp only [map_sub, map_mul, map_pow, hΘ] at a2
  have v : V.valuation (T.ev (η • x) (m.z i)) = 1 := by
    obtain ⟨l, v⟩ := aux_eq_lem_5564 c'.1
    have := a2 l i 0
    simp only [coeff_zero_eq_constantCoeff, map_sub, map_mul constantCoeff, map_pow constantCoeff, t2 (m.z _)] at this
    exact (aux_eq_lem_14904 G.1.ne_zero this (a1 l 0) (c'.1.1 i) (t1 _ ▸ u) v).2
  have n : τ (Θ (m.z i)) * (τ (Θ (m.z i)))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (t1 _ ▸ (aux_iff_lem_1376.1 u).1)
  have n1 : aux_sym_4592 V (τ (Θ (m.z i)))⁻¹ := of_complex_lem_202 (a1 i) (t1 _ ▸ u) (n ▸ aux_iff_lem_1414.2 (one_mem _))
  let μ := τ (T.ρ η⁻¹ (m.z i)) ^ p * (τ (Θ (m.z i)))⁻¹
  have μ1 : aux_sym_4592 V μ := aux_lem_2365 (mem_of_complex_lem_116 (aux_lt_lem_1282 G) (k.2 x I τ c i)).1 n1
  have aux_sym_3731 : V.valuation (constantCoeff μ) = 1 := by simp [μ, t1, t2, u, v, -map_inv]
  obtain ⟨J, σ, c2⟩ := (aux_sym_9412 T m V p G _).1 (o.aux_sym_303 (t := .mk0 _ (aux_iff_lem_1376.1 aux_sym_3731).1) aux_sym_3731)
  have d : ∀ j, ∀ f ∈ m.A V ⊤, T.aux_sym_235 j f → τ (Φ f) * μ ^ j ∈ aux_sym_6401 V _ := fun j f r d => e f ▸ (aux_lem_19178 G θ c.2.2.1 rfl c2 (aux_lem_8148 d)
    (aux_lem_9251 (σ.comp (T.ρ η')) (k'.2 _ J σ c2) r)).2 fun l => by
      convert add_mem (mem_of_complex_lem_179 (aux_lem_2140 (a2 l i) n1)) (mem_of_complex_lem_116 (aux_lt_lem_1282 G) (k.2 x I τ c l)) using 1
      linear_combination (τ (T.ρ η⁻¹ (m.z l)) ^ p) * n
  have z : ∀ i, aux_sym_4592 V (τ (Φ (m.z i))) := fun i => of_complex_lem_202 μ1 aux_sym_3731 (by simpa [mul_comm] using (d 1 _ (m.aux_mem_lem_1810 V i) (m.aux_sym_7014 i)).1)
  have aux_sym_5491 : ∀ r : m.A V ⊤, aux_sym_4592 V (τ (Φ r.1)) := fun r => aux_lem_9251 (τ.comp (Φ : T.R →ₐ[aux_sym_4014] T.R)) z r.2
  refine ⟨z, ⟨W.1, gb, _, aux_sym_6281 I, sum_mem_lem_11, fun j r l y n => (gb _).2.1 (aux_iff_lem_1143.2 ((W.2 _ (aux_sym_5491 _)).2.2 ?_))⟩, F⟩
  have μ2 := aux_iff_lem_1414.2 (pow_mem (aux_iff_lem_1414.1 μ1) j)
  refine ((aux_iff_lem_573 (aux_sym_5491 _) μ2).1 (of_complex_sum_lem_2 G c _ (fun n => d j _ (r n).2 (l n)) ?_ n)).resolve_right (aux_lem_16146 (by simp [aux_sym_3731]))
  convert aux_lem_2140 ((W.2 _ ?_).2.1 y) μ2 using 1
  · simp only [map_sum, map_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [map_sum]
    exact aux_iff_lem_1414.2 (sum_mem fun n _ => map_mul τ _ _ ▸ aux_iff_lem_1414.1 (aux_lem_2365 (aux_sym_5491 _) ((aux_sym_9412 T m V p G x).2 I τ c ⟨_, (sum_mem_lem_11 n).1⟩).1))
theorem aux_lem_13638 (aux_sym_9412 : auxDef_3965) (aux_sym_1793 : complexCoeffDef_5) (aux_sym_7758 : ringHomComplexCoeffDef_4) (G : AuxStruct77 m V p) (n : aux_sym_9982 m m g⁻¹ < 2 * p ^ T.n) (b : aux_sym_5800 s g Φ) (c : auxDef_1495 m V x I τ)
    (r : m.AuxNs243 aux_sym_4014 x) (z : ∀ i, aux_sym_4592 V (τ (Φ (m.z i)))) (W : aux_sym_7418 m V τ w) (h : AuxNs2423 m V p Φ w) (a : f ∈ m.B V (m.Γ ⊓ aux_sym_4629 g m.Γ))
    (d : T.aux_sym_235 j f) : aux_sym_4592 V (τ f) := by
  replace aux_sym_9412 := fun a h => aux_iff_lem_1414.1 ((aux_sym_9412 T m V p G x).2 I τ c ⟨a, h⟩).1
  obtain ⟨u, v, _, μ, l, h⟩ := h
  obtain ⟨i, o⟩ := aux_eq_lem_9173 G u
  obtain ⟨e, k, k', d1, d2, q, y⟩ := aux_sym_8888 G n l l (m.aux_sym_7997.1 a).1 ((aux_sym_4831 _).pow_mem (aux_mem_lem_466 inf_le_left (m.aux_sym_961 i)) j) d (aux_lem_20373 i j) rfl
  replace y := y s Φ b
  have aux_sym_10448 : ∀ k : _ → m.A V ⊤, τ (∑ a, Φ (k a).1 * μ a) ∈ aux_sym_10610 V _ := fun k => map_sum τ _ _ ▸ sum_mem fun a _ => map_mul τ _ _ ▸
    mul_mem (aux_iff_lem_1414.1 (aux_lem_9251 (τ.comp (Φ : T.R →ₐ[aux_sym_4014] T.R)) z (k a).2)) (aux_sym_9412 _ (l a).1)
  set D := ∑ a, Φ (k a).1 * μ a
  have aux_sym_1531 : τ D ≠ 0 := fun t => have t := (W.2 D (aux_iff_lem_1414.2 (aux_sym_10448 k))).2.2 (t ▸ aux_lem_18898); q (h e k d1 t) (h e k' d2 (by
    simpa only [y, Valuation.map_neg, map_mul w.valuation, map_pow, o, one_pow, one_mul] using aux_sym_6681 (aux_sym_7921 u a) t))
  have D1 : τ f * τ D ∈ aux_sym_10610 V _ := by
    rw [← map_mul, ← map_mul, ← map_neg] at y
    rw [← map_mul, aux_injective_lem_259 y, map_neg, map_mul]; exact neg_mem (mul_mem (aux_sym_9412 _ (pow_mem (m.aux_mem_lem_1810 V i) j)) (aux_sym_10448 k'))
  obtain ⟨P, aux_sym_918, aux_sym_3199⟩ := (m.aux_sym_7997.1 a).2
  have := NoZeroDivisors.to_isDomain (AuxNs30 T ℂ)
  refine aux_sym_1793 V _ _ (τ (D ^ P.natDegree)) (by simp [aux_sym_1531]) (fun a => ⟨(aux_sym_7758 T m V p G x I τ c).1 r _ a, (aux_sym_7758 T m V p G x I τ c).1 r _ a⟩) fun N => ?_
  rw [← map_pow, ← Polynomial.aeval_X_pow (R := m.A V ⊤) f, ← Polynomial.aeval_modByMonic_eq_self_of_root (q := P) aux_sym_3199,
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ aux_sym_918)), map_sum, Finset.mul_sum]
  refine aux_iff_lem_1414.2 (sum_mem fun a t => ?_)
  obtain ⟨a', t⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 t)
  convert mul_mem (mul_mem (aux_sym_9412 _ ((Polynomial.X ^ N %ₘ P).coeff a).2) (pow_mem D1 a)) (pow_mem (aux_sym_10448 k) a') using 1
  rw [t, Subring.smul_def, smul_eq_mul]; simp only [map_mul, map_pow]; ring
theorem aux_lt_lem_224 (p0 : p ≠ 0) (b : aux_sym_5800 s g Φ) (h : aux_sym_8003 m V p x (g • x)) (k : ∀ i, T.ev x (e * Φ (m.z i)) ∈ V) (i l : m.κ) :
    V.valuation (T.ev x (e * aux_decl_314 p Φ i l)) < 1 := by
  obtain ⟨-, u, h⟩ := h
  convert V.valuation.map_sub_lt (aux_sym_6681 (k l) (h i)) (aux_sym_6681 (k i) (h l)) using 2
  simp only [map_mul, map_sub, map_pow, b _ _, aux_sym_6412.aux_sym_4673]; ring
theorem AuxNs163.aux_sym_874 (S : AuxNs163 m V e w (m.Γ ⊓ aux_sym_4629 g m.Γ)) (G : AuxStruct77 m V p) (aux_sym_8261 : aux_sym_2654) (b : aux_sym_5800 s g Φ) (F : aux_sym_2950 m V p Φ w) :
    ∃ N : ℕ, ∀ i, e ^ N * Φ (m.z i) ∈ m.B V ⊥ := by
  choose N k using fun i => S.aux_sym_9569 G aux_sym_8261 (aux_sym_10978 b (m.aux_sym_961 i)) (F.mem i)
  refine ⟨∑ i, N i, fun i => ?_⟩
  obtain ⟨a, t⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (f := N) (fun _ _ => zero_le) (Finset.mem_univ i))
  rw [t, pow_add, mul_assoc]; exact aux_sym_9577 (mul_mem (pow_mem S.mem a) (k i))
theorem aux_eq_lem_8935 (d : T.aux_sym_235 j f) (u : V.valuation t.1 = 1) : V.valuation (T.ev (t • x) f) = V.valuation (T.ev x f) := by
  rw [show T.ev (t • x) f = _ from d t x]; simp [u]

theorem aux_decl_242 (aux_sym_8261 : aux_sym_2654) (ge : aux_sym_8992) (aux_sym_9412 : auxDef_3965) (aux_sym_10648 : AuxNs6120) (aux_sym_1793 : complexCoeffDef_5) (aux_sym_7758 : ringHomComplexCoeffDef_4) : aux_sym_10678 := by
  classical
  intro T m V p G 𝓗 δ s Φ x I τ Δ B a b fx c r aux_sym_9054 h
  have ⟨_, _, _, _, K⟩ := G.2
  obtain ⟨S, -, hS⟩ := B.2
  let Y : T.G → Set T.X := fun t => {y | ∃ η η' γ, ∃ u : ℂˣ, aux_sym_7328 m V (.zpowers η) ∧ aux_sym_7328 m V (.zpowers η') ∧ t * γ ∈ 𝓗 ∧
    aux_sym_8003 m V p (η • x) (η' • x) ∧ γ ∈ m.Γ ∧ t * γ * η = η' * δ ∧ V.valuation u.1 = 1 ∧ y = u • γ • η • x}
  have aux_sym_489 : ∀ t, ∀ y ∈ Y t, m.aux_sym_3628 V y := by
    rintro t _ ⟨η, η', γ, u, -, -, -, f, l, -, v, rfl⟩
    exact (f.1.smul l).aux_sym_303 v
  obtain ⟨t, d⟩ : ∃ t, ∀ a : m.A V ⊤, (∀ y ∈ Y t, V.valuation (T.ev y a.1) < 1) → a ∈ m.aux_sym_251 V ⊤ := by_contra fun n => by
    choose f f1 f2 using fun t => show ∃ a : m.A V ⊤, (∀ y ∈ Y t, V.valuation (T.ev y a.1) < 1) ∧ a ∉ m.aux_sym_251 V ⊤ from
      by_contra fun z => n ⟨t, fun a k => by_contra fun l => z ⟨a, k, l⟩⟩
    have := K.aux_sym_9431
    obtain ⟨t, -, k⟩ := Ideal.IsPrime.prod_mem_iff.1 (aux_sym_9054 (∏ t ∈ S, f t) fun η l u v => by
      obtain ⟨η', k, k', q, z⟩ := h η l
      obtain ⟨t, t1, t2⟩ := hS _ q
      have y : _ ∈ Y t := ⟨η, η', _, u, k, k', by simpa using q, z, t2, by group, v, rfl⟩
      rw [← aux_lem_2589 (m.aux_mem_lem_2490 (∏ t ∈ S, f t).2) t2, T.aux_sym_1126, ← Finset.mul_prod_erase S f t1, MulMemClass.coe_mul, map_mul (T.ev _)]
      exact small (f1 t _ y) (m.aux_mem_lem_930 (aux_sym_489 t _ y).1 _ (Subtype.property _)))
    exact f2 t k
  have aux_sym_3823 := aux_lem_5125 b t
  set complex_eq_zero_lem_35 := Φ.trans (T.ρ (t⁻¹ * δ))
  have mv : ∀ {η η' γ : T.G}, t * γ * η = η' * δ → s • t • γ • η • x = η' • x := fun q => by
    rw [← mul_smul t, ← mul_smul (t * _), q, mul_smul, ← T.aux_sym_1126, fx]
  obtain ⟨w₀, F₀, k₀⟩ := aux_sym_734 G aux_sym_3823 (Y t) (fun y k => ⟨aux_sym_489 t y k, by
    obtain ⟨η, η', γ, u, -, k', -, f, l, q, v, rfl⟩ := k
    have o := ((k' _ (Subgroup.mem_zpowers η')).1.2 x).2 c.1
    refine ⟨by rw [T.aux_sym_1126, smul_comm s u, mv q]; exact o.aux_sym_303 v, fun i n => ?_⟩
    rw [aux_eq_lem_8935 (aux_mem_lem_2463 aux_sym_3823 i n).1 v, ← one_mul (aux_decl_314 p complex_eq_zero_lem_35 i n)]
    obtain ⟨f, u, z⟩ := f
    refine aux_lt_lem_224 G.1.ne_zero aux_sym_3823 ⟨f.smul l, u * s, fun i => ?_⟩ (fun i => by rw [one_mul, aux_sym_3823, mv q]; exact o.1 i) i n
    rw [mul_assoc, ← aux_sym_6412.aux_sym_4673, mv q, aux_lem_2589 (m.aux_sym_961 i) l]; exact z i⟩) d
  have aux_sym_826 : t ∈ 𝓗 := by
    obtain ⟨_, ⟨_, _, γ, _, -, -, q, -, l, -⟩, -⟩ := k₀ 1 (one_mem _) (by simp)
    simpa using (B.1 _ q _ (inv_mem l)).2
  obtain ⟨e, S₀⟩ := (F₀.aux_decl_456 G (aux_sym_4293 B aux_sym_826).1 aux_sym_3823 (F₀.aux_sym_374 ge aux_sym_9412 G aux_sym_3823)).aux_decl_321 F₀.aux_sym_7356 (aux_mem_lem_208 t) inf_le_left
  obtain ⟨_, ⟨η, η', γ, u, k, k', h_step_39419, f, l, q, v, rfl⟩, e1⟩ := k₀ e (aux_sym_9577 S₀.mem) S₀.one
  obtain ⟨j, aux_sym_7117⟩ := S₀.dg
  rw [aux_eq_lem_8935 aux_sym_7117 v] at e1
  obtain ⟨I', τ', c'⟩ := (aux_sym_9412 T m V p G _).1 f.1
  let Φ' := complex_eq_zero_lem_35.trans (T.ρ γ⁻¹)
  have b' : aux_sym_5800 s (t * γ) Φ' := fun y f => by rw [AlgEquiv.trans_apply, aux_eq_lem_303, aux_sym_3823, inv_inv, mul_smul]
  have key : ∀ w, aux_sym_7418 m V τ w → (∀ i, aux_sym_4592 V (τ (Φ (m.z i)))) ∧ AuxNs2423 m V p Φ w ∧ aux_sym_2950 m V p Φ w := fun w W => by
    obtain ⟨z, J, F⟩ := trans ge aux_sym_9412 G b b' q k k' c c' (fx.symm ▸ c.1) W fun i => ⟨(S₀.aux_sym_6690 G aux_sym_8261 aux_sym_9412 (aux_sym_5875 G c' l) e1
      (aux_sym_10978 aux_sym_3823 (m.aux_sym_961 i)) (F₀.mem i)).1, fun n => by
        simpa [Φ', m.aux_sym_961 _ _ (inv_mem l), -map_inv] using (S₀.aux_sym_6690 G aux_sym_8261 aux_sym_9412 (aux_sym_5875 G c' l) e1 (aux_mem_lem_2463 aux_sym_3823 i n).2 (aux_sym_5023 (F₀.fr i n))).2 (F₀.fr i n)⟩
    have o := fun i => (W.2 _ (z i)).1
    obtain ⟨γ', l', q', y⟩ := aux_lem_361 G B a h_step_39419 b b' J (F.aux_sym_374 ge aux_sym_9412 G b')
    refine ⟨z, J, W.1, o, ⟨I 0, aux_eq_lem_3178 W (z _) (by rw [c.2.2.1, b, fx]; exact aux_decl_63 G c)⟩, fun i n => y _ _ (aux_mem_lem_2463 b i n).2 (aux_mem_lem_2463 b i n).1 ?_ ?_⟩
    · simp only [map_sub, map_mul, map_pow]
      exact sub_mem (mul_mem (o i) (pow_mem (aux_sym_2275 W.1 n) p)) (mul_mem (o n) (pow_mem (aux_sym_2275 W.1 i) p))
    · simpa only [map_sub (T.ρ γ'), map_mul (T.ρ γ'), map_pow (T.ρ γ'), aux_eq_lem_14426 b b' q', m.aux_sym_961 _ _ l'] using F.fr i n
  have iA := fun a h => ((aux_sym_9412 T m V p G x).2 I τ c ⟨a, h⟩).1
  obtain ⟨w, W, -⟩ := aux_lem_13223 aux_sym_9412 G c
  refine ⟨⟨⟨c, r⟩, ⟨b, fx⟩, fun i => ⟨(key w W).1 i, fun n => (W.2 _ ?_).2.1 ((key w W).2.2.fr i n)⟩⟩, fun w W => ?_⟩
  · rw [map_sub, map_mul, map_mul]
    exact aux_lem_3276 (aux_lem_2365 ((key w W).1 i) (iA _ (pow_mem (m.aux_mem_lem_1810 V n) p))) (aux_lem_2365 ((key w W).1 n) (iA _ (pow_mem (m.aux_mem_lem_1810 V i) p)))
  obtain ⟨z, J, F⟩ := key w W
  obtain ⟨N, aux_sym_2971⟩ := S₀.aux_sym_874 G aux_sym_8261 aux_sym_3823 F₀
  have H : ∀ f ∈ m.B V ⊥, T.ρ η⁻¹ (T.ρ γ⁻¹ f) ∈ m.B V ⊥ := fun f y =>
    ((k _ (inv_mem (Subgroup.mem_zpowers η))).1.1 _).2 (aux_sym_7891 (inv_mem l) y)
  set e₁ := T.ρ η⁻¹ (T.ρ γ⁻¹ (e ^ N)) with he
  have e2 : ∀ i, e₁ * Φ (m.z i) ∈ m.B V ⊥ := fun i => by
    let Θ : T.R →+* T.R := Φ'.trans (T.ρ η⁻¹)
    have := m.of_ring_hom_lem_82 (m' := m) (aux_sym_8248 Θ e₁) (fun a y => aux_lem_33340.1 (m.aux_sym_4136 (S := (m.B V ⊥).comap (aux_sym_8248 Θ e₁)) (fun a y => by
      rw [Subring.mem_comap, eq_of_ring_hom_lem_186 _ _ (alg_hom_lem_50 a)]; simpa [Θ] using m.aux_le_lem_1756 bot_le (m.aux_sym_3826 y)) (fun i => by
      rw [Subring.mem_comap, eq_of_ring_hom_lem_186 _ _ (m.aux_sym_7014 i), pow_one, mul_comm]; simpa [he, Θ, Φ'] using H _ (aux_sym_2971 i)) y))
      (aux_lem_33340.1 (((k' _ (Subgroup.mem_zpowers η')).1.1 _).2 (m.aux_le_lem_1756 bot_le (m.aux_mem_lem_1810 V i))))
    rw [eq_of_ring_hom_lem_186 _ _ (aux_lem_8148 (m.aux_sym_7014 i)), pow_one, mul_comm] at this
    convert aux_lem_33340.2 this using 2
    exact aux_eq_lem_11073 fun y => ((aux_eq_lem_303 _ _ (Φ' _)).trans (by rw [b', b, inv_inv, ← mul_smul (t * γ), q, mul_smul, ← T.aux_sym_1126, T.aux_sym_2867])).symm
  obtain ⟨e₂, g1, g2, aux_sym_8244, aux_sym_10718⟩ := aux_decl_44 (H := m.Γ ⊓ aux_sym_4629 δ m.Γ) inf_le_left (H _ (aux_sym_9577 (pow_mem S₀.mem N))) (T.ev x : T.R →+* ℂ)
    (fun _ => aux_sym_6412.aux_mem_lem_769 c.1.1) (by simp [aux_eq_lem_303, e1, -map_inv])
  obtain ⟨j₂, aux_sym_8244⟩ := aux_sym_8244 _ (aux_lem_8148 (aux_lem_8148 (aux_lem_17953 aux_sym_7117 N)))
  have aux_sym_1654 : ∀ i, e₂ * Φ (m.z i) ∈ m.B V (m.Γ ⊓ aux_sym_4629 δ m.Γ) := fun i => m.aux_sym_7997.2 ⟨(aux_sym_4831 _).mul_mem (m.aux_sym_7997.1 g1).1 (aux_sym_10978 b (m.aux_sym_961 i)),
    aux_lem_33340.1 (aux_sym_10718 ((m.B V ⊥).toAddSubmonoid.comap (AddMonoidHom.mulRight (Φ (m.z i)))) fun γ l a y => show _ * a * _ ∈ m.B V ⊥ by
      rw [mul_right_comm, ← aux_sym_10978 b (m.aux_sym_961 i) γ l, ← map_mul]; exact mul_mem (aux_sym_7891 l.1 (e2 i)) y)⟩
  obtain ⟨χ, h_step_41719, h_step_26876⟩ := (aux_sym_6412.aux_iff_lem_218.1 c.1).2
  have aux_sym_10280 := mul_mem g1 (prod_mem (t := χ.support) fun i _ => aux_sym_1654 i)
  have E2 := aux_lem_10103 aux_sym_8244 (prod_mem_of_finset_lem_25 χ.support fun i _ => aux_lem_10103 aux_sym_8244 ((aux_lem_25852 b).2 (m.aux_sym_7014 i)))
  obtain ⟨e₃, S₃⟩ := (F.aux_decl_456 G (aux_sym_4293 B a).1 b J).aux_decl_321 W.1 (aux_mem_lem_208 δ) inf_le_left
  obtain ⟨n, h, h1, u, u1, h2, aux_sym_8753, h3⟩ := S₃.aux_sym_5256 G aux_sym_10648 c aux_sym_10280 E2
  have hB := sub_mem (mul_mem (m.aux_le_lem_1756 inf_le_left u1) aux_sym_10280) (m.aux_le_lem_1756 inf_le_left h1)
  refine ⟨n, h, h1, h2, ?_, fun y v o => ?_⟩
  · have := (W.2 _ (by
      rw [map_sub, map_mul]; exact aux_lem_3276 (aux_lem_2365 (iA _ u1) (aux_lem_13638 aux_sym_9412 aux_sym_1793 aux_sym_7758 G (aux_sym_4293 B a).1 b c r z W J aux_sym_10280 E2)) (iA _ h1))).2.1 h3 0
    rw [coeff_zero_eq_constantCoeff, c.2.2.1, map_sub, Valuation.map_sub_swap] at this
    refine aux_sym_3679 ?_ this
    replace g2 : V.valuation (T.ev x e₂) = 1 := g2
    simp only [map_mul, map_prod, aux_sym_8753, g2, b _ _, fx, one_mul]
    exact Finset.prod_eq_one h_step_26876
  have t := fun i => aux_sym_6412.aux_mem_lem_769 o.1.1 (aux_sym_1654 i)
  have := aux_sym_3679 v (map_sub (T.ev y) _ _ ▸ o.2 _ hB h3)
  simp only [map_mul (T.ev y) u, map_mul (T.ev y) e₂ (∏ _ ∈ _, _), map_prod (T.ev y)] at this
  have P := prod_mem (t := χ.support) fun i _ => t i
  obtain ⟨v1, v2⟩ := aux_lem_9223 (aux_sym_6412.aux_mem_lem_769 o.1.1 g1) P (aux_lem_9223 (m.aux_mem_lem_930 o.1.1 _ u1) (mul_mem (aux_sym_6412.aux_mem_lem_769 o.1.1 g1) P) this).2
  simp only [map_mul (T.ev y), b _ _] at t v2
  refine ⟨aux_sym_6412.aux_iff_lem_218.2 ⟨fun i => aux_mem_lem_1675 v1 (t i), χ, h_step_41719, fun i y => aux_eq_lem_12579 v1 ▸ ?_⟩, e₂, g1, v1, aux_sym_1654⟩
  rw [← Finset.mul_prod_erase _ _ y] at v2
  exact (aux_lem_9223 (t i) (prod_mem fun i _ => t i) v2).1

end aux_sym_6671.aux_sym_9823
