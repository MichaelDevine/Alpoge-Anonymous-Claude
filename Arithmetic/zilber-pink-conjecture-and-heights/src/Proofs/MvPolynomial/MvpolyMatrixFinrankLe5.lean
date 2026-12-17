import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq23
import Proofs.MvPolynomial.MvpolyMatrixFinrankEq10
import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.AuxNs6376
open MvPolynomial Filter aux_sym_2832
open Matrix hiding vec
open aux_sym_9078 (aux_sym_5591 aux_sym_3628 ex)
open aux_sym_9078.F (aux_sym_4014)

section
variable {κ κ' ι ι' : Type} {K : Subfield ℂ} {x : κ → ℂ} {x' : κ' → ℂ} {y : ι → ℂ}
theorem aux_le_lem_7007 (n' : x' ≠ 0) : aux_sym_4696 K x ≤ aux_sym_4696 K (aux_sym_5630 x x') := by
  obtain ⟨o, h⟩ := Function.ne_iff.1 n'
  refine sup_le le_sup_left (Subfield.closure_le.2 ?_)
  rintro _ ⟨c₀, c, rfl⟩
  have := aux_mem_lem_1669 K (aux_sym_5630 x x') (c₀, o) (c, o)
  rwa [aux_eq_lem_2766, div_self h, mul_one] at this
theorem aux_mem_lem_352 (n : x ≠ 0) (n' : x' ≠ 0) (h : ∀ c₀ c, y c / y c₀ ∈ aux_sym_4696 K x) (c₀ c) :
    aux_sym_5630 y x' c / aux_sym_5630 y x' c₀ ∈ aux_sym_4696 K (aux_sym_5630 x x') := by
  obtain ⟨o, ho⟩ := Function.ne_iff.1 n
  have := aux_mem_lem_1669 K (aux_sym_5630 x x') (o, c₀.2) (o, c.2)
  rw [aux_eq_lem_2766, div_self ho, one_mul] at this
  rw [aux_eq_lem_2766]
  exact mul_mem (aux_le_lem_7007 n' (h _ _)) this
theorem eq_of_subfield_complex_lem_9 (R : aux_sym_8642) [Fintype κ] [Fintype ι] [IsAlgClosed K] {n : ℕ} {t : Fin n → ℂ} (aux_sym_5336 : AlgebraicIndependent ℚ t)
    (aux_sym_9236 : ∀ j, t j ∈ K) (aux_sym_4183 : ∀ s ∈ K, IsAlgebraic (Subfield.closure (Set.range t)) s) (x0 : x ≠ 0) (aux_sym_3129 : y ≠ 0)
    (h1 : ∀ j, t j ∈ aux_sym_4696 aux_sym_4014 x) (h2 : ∀ E c₀ c, y c / y c₀ ∈ aux_sym_4696 E x)
    (h3 : ∀ E, (∀ j, t j ∈ E) → ∀ c₀ c, x c / x c₀ ∈ aux_sym_4696 E y) : aux_sym_332 aux_sym_4014 x = aux_sym_332 K y + n := by
  have t0 : (fun o : Option (Fin n) => o.elim 1 t) ≠ 0 := fun e => one_ne_zero (congrFun e none)
  have aux_sym_3184 : ∀ E : Subfield ℂ, (∀ j, t j ∈ E) → ∀ o o' : Option (Fin n), (o.elim 1 t / o'.elim 1 t : ℂ) ∈ E :=
    fun E hE o o' => div_mem (by cases o; exacts [one_mem E, hE _]) (by cases o'; exacts [one_mem E, hE _])
  generalize hK₀ : aux_sym_4696 aux_sym_4014 (fun o : Option (Fin n) => o.elim 1 t) = K₀
  have h_step_15108 : ∀ j, t j ∈ K₀ := fun j => by
    have := aux_mem_lem_1669 aux_sym_4014 (fun o : Option (Fin n) => o.elim 1 t) none (some j)
    rw [hK₀] at this; simpa using this
  have aux_sym_7842 : K₀ ≤ K := by
    rw [← hK₀]
    exact sup_le (le_of_complex_lem_46 K) (Subfield.closure_le.2 (by rintro _ ⟨o, o', rfl⟩; exact aux_sym_3184 K aux_sym_9236 _ _))
  have r1 := (R _ _ aux_sym_4014 _ _ t0 x0).2.1
  have r2 := (R _ _ aux_sym_4014 _ _ x0 t0).2.2.1.1 fun o o' => aux_lem_4536 (aux_sym_3184 _ h1 _ _)
  have aux_sym_1252 := aux_le_lem_6591 R x0 aux_sym_3129 fun i i' => aux_lem_4536 (h2 K₀ i i')
  have aux_sym_8663 := aux_le_lem_6591 R aux_sym_3129 x0 fun i i' => aux_lem_4536 (h3 K₀ h_step_15108 i i')
  have aux_sym_1726 := ((R _ _ K₀ _ _ aux_sym_3129 aux_sym_3129).2.2.2 K aux_sym_7842).2 fun s hs =>
    aux_lem_18200 (Subfield.closure_le.2 (Set.range_subset_iff.2 h_step_15108)) (aux_sym_4183 s hs)
  rw [of_complex_lem_13 R aux_sym_5336, hK₀] at r1
  omega
theorem eventually_filter_iff_of_mvpoly_lem_4 {α : ι → ι' →₀ ℕ} {N k : ℕ} (hN : ∀ i, (α i).degree = N) (π : ι' → κ) {t : ι' → ℂ} (ht : ∀ i, t i ∈ K)
    {𝒰 : Ultrafilter ℕ} {u : ℕ → κ → ℂ} {v : ℕ → κ' → ℂ} {c c'} (h : AuxNs6773 K 𝒰 (fun m => Sum.elim (fun i => u m i / u m c)
      fun i => v m i / v m c') (Sum.elim (fun i => x i / x c) fun i => x' i / x' c'))
    (ev : ∀ᶠ m in (𝒰 : Filter ℕ), u m c ≠ 0 ∧ v m c' ≠ 0) (h0 : x c ≠ 0) (h_step_51736 : x' c' ≠ 0) {P : MvPolynomial (ι × κ') ℂ}
    (hP : P.IsHomogeneous k) (o : Over K P) : eval (aux_sym_5630 (aux_sym_176 α fun i => x (π i) * t i) x') P = 0 ↔
      ∀ᶠ m in (𝒰 : Filter ℕ), eval (aux_sym_5630 (aux_sym_176 α fun i => u m (π i) * t i) (v m)) P = 0 := by
  have e : ∀ (x : κ → ℂ) (y : κ' → ℂ), x c ≠ 0 → y c' ≠ 0 → (eval (aux_sym_5630 (aux_sym_176 α fun i => x (π i) * t i) y) P = 0 ↔
      eval (aux_sym_5630 (aux_sym_176 α fun i => x (π i) / x c * t i) fun i => y i / y c') P = 0) := fun x y a b =>
    aux_lem_28813 (θ := id) (K := Set.univ) ⟨k, P, hP, fun _ => trivial, rfl⟩ (aux_lem_31065 (aux_lem_7989 hN ⟨x c, a, funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ a]⟩) (aux_lem_26092 b))
  have := h.aux_decl_5 (fun i : ι × κ' => bind₁ (fun j => X (.inl (π j)) * C (t j)) (monomial (α i.1) 1) * X (.inr i.2))
    (fun i => (of_mvpoly_subfield_lem_8 (aux_iff_lem_10.2 ⟨monomial (α i.1) 1, by simp⟩) _ fun j => (mvpoly_complex_of_subfield_lem_2 K _).mul (mvpoly_complex_of_subfield_lem (ht j))).mul
      (mvpoly_complex_of_subfield_lem_2 K _)) P o
  simp only [map_mul, eval_eq_lem_132, eval_X, eval_C, ← eval_eq_of_complex_lem_5 α, Sum.elim_inl, Sum.elim_inr] at this
  exact (e x x' h0 h_step_51736).trans (this.trans (eventually_congr (ev.mono fun m y => (e _ _ y.1 y.2).symm)))
end

theorem mem_of_complex_lem_186 (a : AuxStruct182) {g r M n k : ℕ} {c 𝒯} (hg : aux_sym_8606 g M c 𝒯) {𝔲 : aux_sym_2832.Sub r} {h_step_2034 : aux_sym_2832.Sub (r + n)} (D : aux_sym_2832.AuxNs462 g r M 𝔲)
    (D' : aux_sym_2832.AuxNs462 g (r + n) M h_step_2034) (hu : ∀ S', S' ∈ h_step_2034 ↔ ∃ S ∈ 𝔲, S' = (aux_decl_271 r n)ᵀ * S * aux_decl_271 r n) {κ w : Fin n → ℂ}
    (hw : ∀ j, ex (w j / 2) = κ j + k) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (hX : aux_sym_240 T w ∈ aux_sym_10858 g (r + n)) :
    (∀ j, κ j ∈ aux_sym_4696 aux_sym_4014 (D'.θ (aux_sym_240 T w))) ∧ ∀ E, (∀ i i', D.θ T i' / D.θ T i ∈ aux_sym_4696 E (D'.θ (aux_sym_240 T w))) ∧
      ((∀ j, κ j ∈ E) → ∀ i i', D'.θ (aux_sym_240 T w) i' / D'.θ (aux_sym_240 T w) i ∈ aux_sym_4696 E (D.θ T)) := by
  choose ρ hρ using aux_eq_lem_2464 (r := r) (n := n)
  choose ι h_step_47526 ι2 using aux_lem_26423 (r := r) n
  obtain ⟨c₀, h₀⟩ := ((a.b.aux_sym_9596 g r M c 𝒯 hg).off T hT).2 none
  refine ⟨fun j => ?_, fun E => ⟨fun i i' => ?_, fun hE i i' => ?_⟩⟩
  · let o : aux_sym_6554 (r + n) := some ⟨(Fin.natAdd r j, Fin.natAdd r j), le_rfl⟩
    have v1 : ∀ i, aux_sym_317 o (Fin.castAdd n i) = aux_sym_317 none i := fun i => by simp [o, aux_sym_317, aux_ne_lem_95]
    have := mem_of_subfield_complex_lem_12 D' aux_sym_4014 hX (β := Finsupp.single (o, c₀) 1) (β' := Finsupp.single (none, c₀) 1)
      ⟨by simp, fun S' hS' => by
        obtain ⟨S, -, rfl⟩ := (hu S').1 hS'
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), eq_of_matrix_lem_659 (aux_eq_lem_15327 n), eq_of_matrix_lem_659 (aux_eq_lem_15327 n)]
        simp only [v1]; rfl⟩
    simp only [aux_sym_6281, Finsupp.prod_single_index, pow_zero, pow_one] at this
    rw [complex_prod_eq_lem_9 a.l a.b.hB1 hT _ v1, complex_prod_eq_lem_9 a.l a.b.hB1 hT _ (o₁ := none) (fun _ => rfl), mul_div_mul_left _ _ h₀,
      Finset.prod_eq_single j (fun j' _ h => by simp [o, aux_sym_317, h, ex]) (by simp)] at this
    have e1 : aux_sym_317 o (Fin.natAdd r j) = 1 := by simp [o, aux_sym_317]
    simp only [e1, Rat.cast_one, one_mul, mul_one, hw] at this
    simp only [aux_sym_317, Option.elim, Rat.cast_zero, zero_mul, zero_div, ex, mul_zero, Complex.exp_zero,
      Finset.prod_const_one, div_one] at this
    simpa using sub_mem this (natCast_mem _ k)
  · have := mem_of_subfield_complex_lem_12 D' E hX (aux_lem_9460 (fun x => (ι x.1, x.2)) (fun S' hS' => by
      obtain ⟨S, hS, rfl⟩ := (hu S').1 hS'
      exact ⟨S, hS, fun x => by rw [eq_of_matrix_lem_659 (aux_eq_lem_15327 n)]; simp only [h_step_47526]⟩) (D.hom i' i))
    have e : ∀ x : aux_sym_3063 g r M, co M (aux_sym_240 T w) (ι x.1, x.2) = co M T x := fun x => by
      rw [complex_prod_eq_lem_9 a.l a.b.hB1 hT _ (h_step_47526 x.1)]; simp [ι2, ex]
    simp only [aux_eq_lem_11206, e] at this
    exact this
  · have := mem_of_subfield_complex_lem_12 D E hT (aux_lem_9460 (fun x => (ρ x.1, x.2)) (fun S hS =>
      ⟨_, (hu _).2 ⟨S, hS, rfl⟩, fun x => by rw [eq_of_matrix_lem_659 (aux_eq_lem_15327 n)]; simp only [hρ]⟩) (D'.hom i' i))
    have e : co M (aux_sym_240 T w) = fun x => co M T (ρ x.1, x.2) * _ := funext fun x => complex_prod_eq_lem_9 a.l a.b.hB1 hT _ (hρ x.1) x.2
    have aux_sym_10772 : ∀ β, aux_sym_6281 (fun x : aux_sym_3063 g (r + n) M => ∏ j, ex ((aux_sym_317 x.1 (Fin.natAdd r j) : ℂ) *
        (w j * aux_sym_317 x.1 (Fin.natAdd r j)) / 2)) β ∈ aux_sym_4696 E (D.θ T) := fun β =>
      prod_mem fun x _ => pow_mem ((le_sup_left : _ ≤ aux_sym_4696 E _) (prod_mem fun j _ => by
        rcases aux_sym_3385 x.1 (Fin.natAdd r j) with h | h
        · simp [h, ex]
        · simp only [h, Rat.cast_one, one_mul, mul_one, hw]; exact add_mem (hE j) (natCast_mem E k))) _
    simp only [aux_eq_lem_11206] at this
    change aux_sym_6281 _ _ / aux_sym_6281 _ _ ∈ _
    rw [e, aux_lem_22959, aux_lem_22959, mul_div_mul_comm]
    exact mul_mem this (div_mem (aux_sym_10772 _) (aux_sym_10772 _))

theorem aux_lem_28567 (a : AuxStruct182) (x : AuxStruct44) (y : AuxStruct119) : auxDef_8187 := by
  intro l1 _ _ al S g
  refine AuxNs1460.mono (AuxNs1460.aux_decl_400 (a.b.fld_134 g) (AuxNs1460.aux_decl_400 (a.b.fld_2600 g) (AuxNs1460.aux_decl_400 (a.emb g) (al g)))) ?_
  rintro M M0 ⟨⟨c, 𝒯, hg⟩, mu, em, al⟩ aux_sym_9946 f ⟨r, 𝔲, D, B⟩ n κ K aux_sym_5336 aux_sym_5555 aux_sym_9236 aux_sym_4183
  have aux_sym_10261 := ((S.C B.D).base M M0 aux_sym_9946).1
  let φ : AuxNs4330 r ℚ →ₗ[ℚ] AuxNs4330 (r + n) ℚ :=
    { toFun := fun S => (aux_decl_271 r n)ᵀ * S * aux_decl_271 r n
      map_add' := fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by simp }
  have hu : ∀ S', S' ∈ 𝔲.map φ ↔ ∃ S ∈ 𝔲, S' = (aux_decl_271 r n)ᵀ * S * aux_decl_271 r n := fun S' =>
    ⟨fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩, fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩⟩
  have fr := (Submodule.equivMapOfInjective φ (fun S S' e => (eq_of_matrix_lem_196 (aux_eq_lem_15327 n) S).symm.trans
    ((congrArg (aux_decl_271 r n * · * (aux_decl_271 r n)ᵀ) e).trans (eq_of_matrix_lem_196 (aux_eq_lem_15327 n) S'))) 𝔲).finrank_eq
  generalize 𝔲.map φ = h_step_2034 at hu fr
  obtain ⟨D'⟩ := mu (r + n) h_step_2034 fun S' h => by
    obtain ⟨S, h', rfl⟩ := (hu S').1 h
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, (D.symm S h').eq, Matrix.mul_assoc]
  have hw : ∀ (k : ℕ) j, ∃ w, ex (w / 2) = κ j + k := fun k j => by
    have h0 : κ j + k ≠ 0 := fun h => aux_sym_5336.transcendental j (by
      rw [eq_neg_of_add_eq_zero_left h]; exact (isAlgebraic_nat k).neg)
    refine ⟨Complex.log (κ j + k) / (Real.pi * Complex.I), ?_⟩
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [ex, ← Complex.exp_log h0, Complex.exp_log h0]
    convert Complex.exp_log h0 using 2
    field_simp
  choose w hw using hw
  obtain ⟨e1, e2⟩ := em r 𝔲 D n _ D' κ hu aux_sym_5336 K w aux_sym_5555 aux_sym_9236 aux_sym_4183 hw
  choose π τ h_step_44369 h_step_3313 using e1
  refine ⟨⟨r + n, h_step_2034, D', B⟩, fun k p => (aux_sym_240 p.1 (w k), p.2), fun p hp => ?_, fun 𝒰 p hp => ?_⟩
  · have sd : ∀ r 𝔲 (D : aux_sym_2832.AuxNs462 g r M 𝔲), ∀ p ∈ B.X r, (f ⟨r, 𝔲, D, B⟩).aux_sym_251.sd p + Module.finrank ℚ 𝔲 + aux_sym_9078.sd (aux_sym_358 p.1) =
        aux_sym_5355 (aux_sym_2974 𝔲 p.1) p.1 + B.E.sd (B.aux_decl_311 p) := fun r 𝔲 D p hp =>
      let L := (l1 g r B).1 𝔲 D.symm p hp
      (congrArg (· + _) (al r 𝔲 D aux_sym_9946 B _ _ _ aux_sym_10261 _ p (((l1 g r B).2 _ p).1 L.1).1 le_sup_right).2).trans L.2.2.2
    have ar : ∀ {s s' u t m m' e : ℕ}, s + u + t = m + e → s' + u + t = m' + e →
        (m' ≤ m + n → s' ≤ s + n) ∧ (m + n ≤ m' → s + n ≤ s') := by omega
    have s2 := fun k => ar (sd r 𝔲 D p hp) (by
      have t : aux_sym_358 (aux_sym_240 p.1 (w k)) = aux_sym_358 p.1 :=
        (aux_eq_lem_15862 a.l (aux_eq_lem_4228 a.l _ hp.1).1 (isSymm_diagonal _)).2.1.trans (aux_eq_lem_4228 a.l _ hp.1).2.1
      have := sd _ _ D' (aux_sym_240 p.1 (w k), p.2) ⟨(h_step_3313 k _ hp.1).1, hp.2⟩
      rwa [← fr, AuxNs6218.aux_decl_311, t] at this)
    obtain ⟨aux_sym_7858, k, aux_sym_755⟩ := e2 _ hp.1
    refine ⟨fun k => ⟨⟨(h_step_3313 k _ hp.1).1, hp.2⟩, ?_, (s2 k).1 (aux_sym_7858 k).2⟩, k, ((s2 k).1 (aux_sym_7858 k).2).antisymm ((s2 k).2 aux_sym_755)⟩
    obtain ⟨u1, aux_sym_8753⟩ := mem_of_complex_lem_186 a hg D D' hu (hw k) hp.1 (h_step_3313 k _ hp.1).1
    have n1 := D.aux_sym_82 hp.1
    have aux_sym_6544 := D'.aux_sym_82 (h_step_3313 k _ hp.1).1
    have aux_sym_1186 := aux_sym_10261.model.ne _ hp.2
    exact eq_of_subfield_complex_lem_9 a.k.hRK aux_sym_5336 aux_sym_9236 aux_sym_4183 (aux_ne_zero_lem_73 aux_sym_6544 aux_sym_1186) (aux_ne_zero_lem_73 n1 aux_sym_1186) (fun j => aux_le_lem_7007 aux_sym_1186 (u1 j))
      (fun E => aux_mem_lem_352 aux_sym_6544 aux_sym_1186 (aux_sym_8753 E).1) fun E h => aux_mem_lem_352 n1 aux_sym_1186 ((aux_sym_8753 E).2 h)
  · have hc : Countable (Subfield.closure (Set.range κ)) := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)
    obtain ⟨⟨h_step_53088, hm⟩, hd⟩ := a.b.aux_sym_4840 g r M c 𝒯 hg
    have hd' := of_complex_continuous_lem_11 a.G.f.fld_560 (fun i => ((x.aux_lem_9062 B.D).2.1 _ (aux_sym_10261.aux_sym_5811 i).1).1) aux_sym_10261.model.ne fun z h =>
      closure_mono (fun _ m => by exact ⟨m.1.1, fun i j => aux_sym_7193 a x y _ _ M _ M0 aux_sym_9946 m.2 j i⟩)
        ((x.aux_sym_1033 B.D).2.2 ⊤ z ⟨h, fun _ _ _ _ => trivial, aux_sym_6671.L.aux_lem_29828⟩)
    obtain ⟨c₀, T, hT, ev⟩ := eventually_filter_ne_zero_of_finset_lem hm 𝒰 fun m => (hp m).1
    obtain ⟨h_step_49064, T', hT', aux_sym_6025⟩ := eventually_filter_ne_zero_of_finset_lem aux_sym_10261.model 𝒰 fun m => (hp m).2
    obtain ⟨ξ, hξ⟩ := (a.k.aux_sym_4465 _ K 𝒰 (fun m => Sum.elim (aux_sym_9078.F.aux_sym_138 (co M) c₀ (p m).1) (aux_sym_9078.F.aux_sym_138 ((S.C B.D).θ M) h_step_49064 (p m).2))
      ((Algebraic.countable (Subfield.closure (Set.range κ)) ℂ).mono aux_sym_4183).to_subtype).1
    obtain ⟨q, a1, a2, a3⟩ := ne_zero_of_complex_eventually_lem hm hd (le_of_complex_lem_46 K) (fun m => (hp m).1) hT ev (hξ.comp Sum.inl)
    obtain ⟨q', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := ne_zero_of_complex_eventually_lem aux_sym_10261.model hd' (le_of_complex_lem_46 K) (fun m => (hp m).2) hT' aux_sym_6025 (hξ.comp Sum.inr)
    rw [← Sum.elim_comp_inl_inr ξ, show ξ ∘ _ = _ from a3.symm, show ξ ∘ _ = _ from aux_sym_5404.symm] at hξ
    have aux_sym_2598 := (ev.and aux_sym_6025).mono fun m h => And.intro h.1.1 h.2.1
    obtain ⟨N, hN⟩ := aux_eq_lem_16590 D
    obtain ⟨N', hN'⟩ := aux_eq_lem_16590 D'
    refine ⟨(q, q'), ⟨⟨a1, aux_sym_8407⟩, ?_⟩, fun k => ⟨⟨(h_step_3313 k _ a1).1, aux_sym_8407⟩, ?_⟩⟩ <;> rintro _ ⟨j, P, h1, h2, rfl⟩
    · have := eventually_filter_iff_of_mvpoly_lem_4 hN id (t := fun _ => 1) (fun _ => K.one_mem) hξ aux_sym_2598 a2 aux_sym_6691 h1 h2
      simp only [id, mul_one] at this
      exact this
    · have := eventually_filter_iff_of_mvpoly_lem_4 hN' (π k) (h_step_44369 k) hξ aux_sym_2598 a2 aux_sym_6691 h1 fun m => le_of_complex_lem_46 K (h2 m)
      simp only [← (h_step_3313 k _ a1).2, fun m => funext fun i => ((h_step_3313 k _ (hp m).1).2 i).symm] at this
      exact this
end AuxNs1671.AuxNs6376
