import Proofs.WittVector.WittMvpolyMatrix62
import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.WittVector.WittMvpolyRingHom7
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section Taylor
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

private theorem eq_of_ring_hom_lem_144 {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E) (f
    : A →+* B)
    (z : aux_sym_3628 p ι A) : aux_sym_3628.map g (aux_sym_3628.map f z) = aux_sym_3628.map (g.comp f) z := by
  funext l
  ext j
  simp only [aux_sym_3628.map, WittVector.map_coeff, RingHom.comp_apply]

private theorem eq_of_ring_hom_lem_99 {A B : Type} [CommRing A] [CommRing B] (f : AuxStruct4 A dep →+* AuxStruct4 B dep)
    (hf : ∀ v, f (X v) = X v) : aux_sym_3628.map f (aux_sym_3790 p dep A) = aux_sym_3790 p dep B := by
  funext l
  ext1 j
  rw [aux_sym_3628.map, WittVector.map_coeff]
  by_cases hj : j < dep l
  · rw [AuxNs5079.coeff_eq_lem_45 hj, AuxNs5079.coeff_eq_lem_45 hj, hf]
  · simp [aux_sym_3790, hj]

private theorem ring_hom_coeff_eq_lem_4 (x : aux_sym_3628 p ι S) (I : aux_sym_87 dep) (Q : AuxStruct4 K dep) :
    (ev K dep (aux_sym_3628.map (C : S →+* AuxStruct4 S dep) x + aux_sym_3790 p dep S) Q).coeff I = ev K dep x (D p K I Q) := by
  have h : mapAlgHom (ev K dep x) (aux_sym_1175 p dep K Q) =
      ev K dep (aux_sym_3628.map (C : S →+* AuxStruct4 S dep) x + aux_sym_3790 p dep S) Q := by
    rw [aux_sym_1175, aux_eq_lem_16167, aux_sym_3628.eq_of_ring_hom_lem_9, eq_of_ring_hom_lem_144,
      eq_of_ring_hom_lem_99 (A := AuxStruct4 K dep) (B := S) _ fun v => by
          rw [RingHom.coe_coe, mapAlgHom_apply, map_X]]
    refine DFunLike.congr_fun (aux_eq_lem_8218 fun l => ?_) Q
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    congr 1
    refine AuxNs5079.witt_coeff_iff_lem_4.2 fun j hj => ?_
    rw [aux_sym_3628.map, aux_sym_3628.map, WittVector.map_coeff, WittVector.map_coeff, AuxNs5079.coeff_eq_lem_45 hj]
    exact (map_C _ _).trans (congrArg C (aux_lem_23598 x _))
  rw [← h, mapAlgHom_apply, coeff_map]
  rfl
end Taylor

section Shift
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] {N :
    ℕ} (m : ℕ)
  (j₁ j₂ : Fin N)

private def auxDef_12839 : aux_sym_3628 p (Fin N) (AuxStruct4 S fun _ : Fin N => m + 1) :=
  fun l => if l = j₁ ∨ l = j₂ then aux_sym_3790 p (fun _ : Fin N => m + 1) S l else 0

private def auxDef_2359 (z : aux_sym_3628 p (Fin N) (MvPolynomial (aux_sym_384 fun _ : Fin N => m + 1) S)) :
    aux_sym_3628 p (Fin N) (MvPolynomial (aux_sym_384 fun _ : Fin N => m + 1) (AuxStruct4 S fun _ : Fin N => m + 1)) :=
  aux_sym_3628.map ((mapAlgHom (IsScalarTower.toAlgHom K S (AuxStruct4 S fun _ : Fin N => m + 1)) :
      MvPolynomial (aux_sym_384 fun _ : Fin N => m + 1) S →ₐ[K]
        MvPolynomial (aux_sym_384 fun _ : Fin N => m + 1) (AuxStruct4 S fun _ : Fin N => m + 1)) : _ →+* _) z +
    aux_sym_3628.map ((IsScalarTower.toAlgHom K (AuxStruct4 S fun _ : Fin N => m + 1)
      (MvPolynomial (aux_sym_384 fun _ : Fin N => m + 1) (AuxStruct4 S fun _ : Fin N => m + 1)) :
      (AuxStruct4 S fun _ : Fin N => m + 1) →ₐ[K] MvPolynomial (aux_sym_384 fun _ : Fin N => m + 1) (AuxStruct4 S fun _ :
          Fin N => m + 1)) :
        _ →+* _) (auxDef_12839 p S m j₁ j₂)

private def wittRingHomDef_9 (u : Fin 2 → WittVector p S) : Fin 2 → WittVector p (AuxStruct4 S fun _ : Fin N => m +
    1) :=
  fun i => WittVector.map (C : S →+* AuxStruct4 S fun _ : Fin N => m + 1) (u
      i) + auxDef_12839 p S m j₁ j₂ (![j₁, j₂] i)
end Shift

section Extract
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {N m : ℕ} {j₁ j₂ : Fin N}

omit [Fact (Nat.Prime p)] in
private theorem aux_ne_lem_220 (a : aux_sym_87 fun _ : Fin N => m + 1) :
    auxDef_7581 m j₁ j₂ p (a.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) = auxDef_7581 m j₁ j₂ p a :=
        by
  have h0 : auxDef_7581 m j₁ j₂ p (a.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) = 0 := by
    rw [auxDef_7581, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun v aux_sym_6589 => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at aux_sym_6589
    rw [auxDef_6999, if_pos (by tauto), smul_zero]
  conv_rhs => rw [← Finsupp.filter_add_filter_not a fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂]
  unfold auxDef_7581 at h0 ⊢
  rw [map_add, h0, add_zero]

private theorem aux_eq_zero_lem_267 {f : aux_sym_87 fun _ : Fin N => m + 1}
    (hf : ∀ v ∈ f.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) (h0 : auxDef_7581 m j₁ j₂ p f = 0) : f = 0 := by
  rw [auxDef_7581, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at h0
  by_contra aux_sym_8036
  obtain ⟨v, aux_sym_6589⟩ := Finsupp.ne_iff.1 aux_sym_8036
  have hmem : v ∈ f.support := Finsupp.mem_support_iff.2 aux_sym_6589
  have h := h0 v hmem
  rw [auxDef_6999, if_neg (not_or.2 (hf v hmem)), smul_eq_mul] at h
  exact aux_sym_6589 ((mul_eq_zero.1 h).resolve_right (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))

omit [Fact (Nat.Prime p)] in
private theorem eq_of_mvpoly_coeff_lem_14 {S : Type} [CommRing S] [Algebra K S] (t : S)
    (z : aux_sym_3628 p (Fin N) (MvPolynomial (aux_sym_384 fun _ : Fin N => m + 1) S))
    (hz : ∀ v : aux_sym_384 (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v)
    (a : aux_sym_87 fun _ : Fin N => m + 1) (ha : ∀ v ∈ a.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) :
    ev K (fun _ : Fin N => m + 1) z (monomial a 1) = monomial a (t ^ ((m + 1) * auxDef_7581 m j₁
        j₂ p a)) := by
  rw [ev, aeval_monomial, map_one, one_mul]
  have e : ∀ v ∈ a.support, ((z v.1.1).coeff v.1.2) ^ a v =
      C ((t ^ ((m + 1) * p ^ v.1.2)) ^ a v) * X v ^ a v := by
    intro v aux_sym_6589
    rw [hz v (ha v aux_sym_6589).1 (ha v aux_sym_6589).2, mul_pow, ← map_pow]
  refine (Finset.prod_congr rfl e).trans ?_
  rw [Finset.prod_mul_distrib, prod_X_pow_eq_monomial, ← map_prod, C_mul_monomial, mul_one]
  congr 1
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, auxDef_7581, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
  rw [auxDef_6999, if_neg (not_or.2 (ha v aux_sym_6589)), smul_eq_mul]
  ring

private theorem aux_eq_lem_6178 (a : aux_sym_87 fun _ : Fin N => m + 1)
    (ha : ∀ v ∈ a.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) :
    mvpolyAlgHomAevalDef_35 m j₁ j₂ K (monomial a 1) = monomial a 1 := by
  rw [mvpolyAlgHomAevalDef_35, aeval_monomial, map_one, one_mul]
  refine (Finset.prod_congr rfl fun v aux_sym_6589 => ?_).trans prod_X_pow_eq_monomial
  dsimp only
  rw [if_neg (ha v aux_sym_6589).1, if_neg (ha v aux_sym_6589).2]

private theorem eq_of_witt_mvpoly_lem_4 {S : Type} [CommRing S] [Algebra K S] (aux_sym_8036 : j₁ ≠ j₂)
    (u : Fin 2 → WittVector p S) (z : aux_sym_3628 p (Fin N) (MvPolynomial (aux_sym_384 fun _ : Fin N => m + 1) S))
    (h1 : WittVector.map constantCoeff (z j₁) = u 0) (h2 : WittVector.map constantCoeff (z j₂) = u
        1)
    (a : aux_sym_87 fun _ : Fin N => m + 1) (ha : ∀ v ∈ a.support, ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) :
    ∃ q : AuxStruct4 K fun _ : Fin 2 => m + 1, mvpolyAlgHomAevalDef_35 m j₁ j₂ K (monomial a 1) = C q ∧
      ev K (fun _ : Fin 2 => m + 1) u q = constantCoeff (ev K (fun _ : Fin N => m + 1) z (monomial
          a 1)) := by
  refine ⟨∏ v ∈ a.support, X (⟨(if v.1.1 = j₁ then 0 else 1, v.1.2), v.2⟩ : aux_sym_384 fun _ : Fin 2 => m
      + 1) ^ a v,
    ?_, ?_⟩
  · rw [mvpolyAlgHomAevalDef_35, aeval_monomial, map_one, one_mul]
    refine (Finset.prod_congr rfl fun v aux_sym_6589 => ?_).trans (map_prod C _ _).symm
    dsimp only
    refine (congrArg (· ^ a v) ?_).trans (map_pow C _ _).symm
    split_ifs with h h' <;> first | rfl | exact absurd ⟨h, h'⟩ (ha v aux_sym_6589)
  · have hR : ev K (fun _ : Fin N => m + 1) z (monomial a 1) = ∏ v ∈ a.support, ((z v.1.1).coeff
      v.1.2) ^ a v := by
      rw [ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [hR]
    refine (map_prod _ _ _).trans ((Finset.prod_congr rfl fun v aux_sym_6589 => ?_).trans
        (map_prod _ _ _).symm)
    refine (map_pow _ _ _).trans ((congrArg (· ^ a v) ?_).trans (map_pow _ _ _).symm)
    refine (aux_lem_23598 u _).trans ?_
    show (u (if v.1.1 = j₁ then 0 else 1)).coeff v.1.2 = constantCoeff ((z v.1.1).coeff v.1.2)
    rw [← WittVector.map_coeff]
    have hv' : v.1.1 = j₁ ∨ v.1.1 = j₂ := by have := ha v aux_sym_6589; tauto
    rcases hv' with h | h
    · rw [if_pos h, h, h1]
    · have h' : v.1.1 ≠ j₁ := fun e => aux_sym_8036 (e.symm.trans h)
      rw [if_neg h', h, h2]

private theorem coeff_of_witt_mvpoly_lem_6 {S : Type} [CommRing S] [Algebra K S] (aux_sym_8036 : j₁ ≠ j₂)
    (P : AuxStruct4 K fun _ : Fin N => m + 1) (b : aux_sym_87 fun _ : Fin N => m + 1)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)
    (aux_sym_2099 : ∀ a ∈ P.support, auxDef_7581 m j₁ j₂ p b ≤ auxDef_7581 m j₁ j₂ p a)
    (u : Fin 2 → WittVector p S) (t : S) (z : aux_sym_3628 p (Fin N) (MvPolynomial (aux_sym_384 fun _ : Fin N => m +
        1) S))
    (h1 : WittVector.map constantCoeff (z j₁) = u 0) (h2 : WittVector.map constantCoeff (z j₂) = u
        1)
    (hz : ∀ v : aux_sym_384 (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v) :
    (ev K (fun _ : Fin N => m + 1) z P).coeff b =
      t ^ ((m + 1) * auxDef_7581 m j₁ j₂ p b) * ev K (fun _ : Fin 2 => m + 1) u (coeffDef_38 m j₁ j₂
          K b P) := by
  rw [coeffDef_38]
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, coeff_sum, map_sum, coeff_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have aux_sym_4595 : monomial α (P.coeff α) = P.coeff α • monomial α (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [aux_sym_4595, map_smul, map_smul, coeff_smul, coeff_smul, map_smul, mul_smul_comm]
  congr 1
  have hsplit : monomial α (1 : K) = monomial (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) 1 *
      monomial (α.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) 1 := by
    rw [monomial_mul, mul_one, Finsupp.filter_add_filter_not]
  have hout : ∀ v ∈ (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂).support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂
      := by
    intro v aux_sym_6589
    rw [Finsupp.support_filter, Finset.mem_filter] at aux_sym_6589
    exact aux_sym_6589.2
  have aux_sym_7472 : ∀ v ∈ (α.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)).support, ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠
      j₂) := by
    intro v aux_sym_6589
    rw [Finsupp.support_filter, Finset.mem_filter] at aux_sym_6589
    exact aux_sym_6589.2
  obtain ⟨q, aux_sym_1386, aux_sym_5010⟩ := eq_of_witt_mvpoly_lem_4 (K := K) aux_sym_8036 u z h1 h2 _ aux_sym_7472
  have hw : auxDef_7581 m j₁ j₂ p b ≤ auxDef_7581 m j₁ j₂ p (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1
      ≠ j₂) := by
    rw [aux_ne_lem_220]
    exact aux_sym_2099 α hα
  rw [hsplit, map_mul, map_mul, eq_of_mvpoly_coeff_lem_14 t z hz _ hout, aux_eq_lem_6178 _
      hout, aux_sym_1386,
    coeff_monomial_mul', coeff_monomial_mul', coeff_C]
  by_cases hle : (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) ≤ b
  · have heq : (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) = b := by
      refine le_antisymm hle (tsub_eq_zero_iff_le.1 ?_)
      refine aux_eq_zero_lem_267 (p := p) (j₁ := j₁) (j₂ := j₂)
        (fun v aux_sym_6589 => hb v (Finsupp.support_tsub aux_sym_6589)) ?_
      have h4 : auxDef_7581 m j₁ j₂ p b = auxDef_7581 m j₁ j₂ p (α.filter fun v => v.1.1 ≠ j₁ ∧
          v.1.1 ≠ j₂) +
          auxDef_7581 m j₁ j₂ p (b - α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) := by
        conv_lhs => rw [← add_tsub_cancel_of_le hle]
        exact map_add (Finsupp.weight (auxDef_6999 m j₁ j₂ p)) _ _
      omega
    subst heq
    rw [if_pos le_rfl, if_pos le_rfl, tsub_self, if_pos rfl, one_mul, ← constantCoeff_eq, aux_sym_5010]
  · rw [if_neg hle, if_neg hle, map_zero, mul_zero]

private theorem coeff_eq_lem_22 {S : Type} [CommRing S] (v : aux_sym_384 fun _ : Fin N => m + 1) :
    (auxDef_12839 p S m j₁ j₂ v.1.1).coeff v.1.2 = if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 := by
  simp only [auxDef_12839]
  split_ifs
  · exact AuxNs5079.coeff_lem_88 v
  · exact WittVector.zero_coeff _ _ _

private theorem coeff_finsupp_eq_lem_14 {S : Type} [CommRing S] [Algebra K S]
    (J : aux_sym_87 fun _ : Fin N => m + 1) (I : aux_sym_87 fun _ : Fin 2 => m + 1) :
    (ev K (fun _ : Fin N => m + 1) (auxDef_12839 p S m j₁ j₂) (monomial J 1)).coeff
        (Finsupp.mapDomain (auxDef_3658 m j₁ j₂) I) =
      if J = Finsupp.mapDomain (auxDef_3658 m j₁ j₂) I then 1 else 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  simp only [coeff_eq_lem_22]
  by_cases aux_sym_5952 : ∀ v ∈ J.support, v.1.1 = j₁ ∨ v.1.1 = j₂
  · have e : ∏ v ∈ J.support, (if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 :
        MvPolynomial (aux_sym_384 fun _ : Fin N => m + 1) S) ^ J v = monomial J 1 := by
      rw [← prod_X_pow_eq_monomial]
      exact Finset.prod_congr rfl fun v aux_sym_6589 => by rw [if_pos (aux_sym_5952 v aux_sym_6589)]
    rw [e, coeff_monomial]
  · push_neg at aux_sym_5952
    obtain ⟨v, aux_sym_6589, hv'⟩ := aux_sym_5952
    have hrange : v ∉ Set.range (auxDef_3658 m j₁ j₂) := by
      rintro ⟨w, rfl⟩
      have hσ : ∀ i : Fin 2, ![j₁, j₂] i = j₁ ∨ ![j₁, j₂] i = j₂ := by
        intro i
        fin_cases i <;> simp
      exact (hσ w.1.1).elim hv'.1 hv'.2
    have e0 : ∏ v ∈ J.support, (if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 :
        MvPolynomial (aux_sym_384 fun _ : Fin N => m + 1) S) ^ J v = 0 :=
      Finset.prod_eq_zero aux_sym_6589 (by
          rw [if_neg (not_or.2 hv'), zero_pow (Finsupp.mem_support_iff.1 aux_sym_6589)])
    rw [e0, if_neg]
    · simp
    intro e
    exact Finsupp.mem_support_iff.1 aux_sym_6589 (by
        rw [e]; exact Finsupp.mapDomain_of_notMem_range _ _ hrange)

private theorem aux_injective_lem_193 (aux_sym_8036 : j₁ ≠ j₂) :
    Function.Injective (auxDef_3658 m j₁ j₂ : aux_sym_384 (fun _ : Fin 2 => m + 1) → aux_sym_384 fun _ : Fin N =>
        m + 1) := by
  intro v w h
  have h' := congrArg Subtype.val h
  simp only [auxDef_3658, Prod.mk.injEq] at h'
  refine Subtype.ext (Prod.ext ?_ h'.2)
  have key : ∀ i i' : Fin 2, ![j₁, j₂] i = ![j₁, j₂] i' → i = i' := by
    intro i i' e
    fin_cases i <;> fin_cases i' <;> simp at e ⊢ <;> first | exact aux_sym_8036 e | exact aux_sym_8036 e.symm
  exact key _ _ h'.1

private theorem coeff_finsupp_of_mvpoly_lem_3 {S : Type} [CommRing S] [Algebra K S]
    (z : aux_sym_3628 p (Fin N) (MvPolynomial (aux_sym_384 fun _ : Fin N => m + 1) S)) (P : AuxStruct4 K fun _ : Fin N => m +
        1)
    (b : aux_sym_87 fun _ : Fin N => m + 1) (I : aux_sym_87 fun _ : Fin 2 => m + 1) :
    ((ev K (fun _ : Fin N => m + 1) (auxDef_2359 p K S m j₁ j₂ z) P).coeff b).coeff
        (Finsupp.mapDomain (auxDef_3658 m j₁ j₂) I) =
      (ev K (fun _ : Fin N => m + 1) z (D p K (Finsupp.mapDomain (auxDef_3658 m j₁ j₂) I)
          P)).coeff b := by
  have key : ∀ (F : MvPolynomial (aux_sym_384 fun _ : Fin N => m + 1) S) (c : AuxStruct4 S fun _ : Fin N => m + 1),
      ((mapAlgHom (IsScalarTower.toAlgHom K S (AuxStruct4 S fun _ : Fin N => m + 1)) F *
        IsScalarTower.toAlgHom K (AuxStruct4 S fun _ : Fin N => m + 1)
          (MvPolynomial (aux_sym_384 fun _ : Fin N => m + 1) (AuxStruct4 S fun _ : Fin N => m + 1)) c).coeff b).coeff
          (Finsupp.mapDomain (auxDef_3658 m j₁ j₂) I) =
        F.coeff b * c.coeff (Finsupp.mapDomain (auxDef_3658 m j₁ j₂) I) := by
    intro F c
    rw [IsScalarTower.toAlgHom_apply, algebraMap_eq, mul_comm, coeff_C_mul, mapAlgHom_apply,
        coeff_map]
    simp only [RingHom.coe_coe, IsScalarTower.toAlgHom_apply, algebraMap_eq]
    rw [mul_comm, coeff_C_mul]
  rw [auxDef_2359, aux_decl_174 _ _ P (s := insert (Finsupp.mapDomain (auxDef_3658 m j₁ j₂) I) (aux_sym_1175 p _ K
      P).support)
    (Finset.subset_insert _ _), coeff_sum, coeff_sum,
    Finset.sum_eq_single_of_mem _ (Finset.mem_insert_self _ _)]
  · rw [← aux_eq_lem_16167, ← aux_eq_lem_16167, key, coeff_finsupp_eq_lem_14, if_pos rfl, mul_one]
  · intro J _ aux_sym_5952
    rw [← aux_eq_lem_16167, ← aux_eq_lem_16167, key, coeff_finsupp_eq_lem_14, if_neg aux_sym_5952, mul_zero]

private theorem coeff_finsupp_of_witt_lem {S : Type} [CommRing S] [Algebra K S] (aux_sym_8036 : j₁ ≠ j₂)
    (u : Fin 2 → WittVector p S) (I : aux_sym_87 fun _ : Fin 2 => m + 1) (Q : AuxStruct4 K fun _ : Fin 2 => m + 1) :
    (ev K (fun _ : Fin 2 => m + 1) (wittRingHomDef_9 p S m j₁ j₂ u) Q).coeff
        (Finsupp.mapDomain (auxDef_3658 m j₁ j₂) I) =
      ev K (fun _ : Fin 2 => m + 1) u (D p K I Q) := by
  rw [← ring_hom_coeff_eq_lem_4 u I Q, ← coeff_rename_mapDomain _ (aux_injective_lem_193 aux_sym_8036)]
  refine congrArg (fun F : AuxStruct4 S (fun _ : Fin N => m + 1) => F.coeff (Finsupp.mapDomain (auxDef_3658
      m j₁ j₂) I)) ?_
  have h := aux_eq_lem_16167 ((rename (auxDef_3658 m j₁ j₂)).restrictScalars K :
    (AuxStruct4 S fun _ : Fin 2 => m + 1) →ₐ[K] AuxStruct4 S fun _ : Fin N => m + 1)
    (aux_sym_3628.map (C : S →+* AuxStruct4 S fun _ : Fin 2 => m + 1) u + aux_sym_3790 p (fun _ : Fin 2 => m + 1) S) Q
  rw [AlgHom.restrictScalars_apply] at h
  rw [h]
  refine DFunLike.congr_fun (aux_eq_lem_8218 (p := p) (ι := Fin 2) (K := K) (dep := fun _ : Fin 2 => m + 1)
    (S := AuxStruct4 S fun _ : Fin N => m + 1) fun i => ?_) Q
  simp only [wittRingHomDef_9, aux_sym_3628.map, Pi.add_apply]
  rw [map_add, map_add, map_add]
  congr 1
  · refine AuxNs5079.witt_coeff_iff_lem_4.2 fun k _ => ?_
    simp [WittVector.map_coeff]
  · refine AuxNs5079.witt_coeff_iff_lem_4.2 fun k hk => ?_
    have hσ : auxDef_12839 p S m j₁ j₂ (![j₁, j₂] i) = aux_sym_3790 p (fun _ : Fin N => m + 1) S (![j₁, j₂]
        i) := by
      simp only [auxDef_12839]
      rw [if_pos]
      fin_cases i <;> simp
    rw [hσ, WittVector.map_coeff, AuxNs5079.coeff_eq_lem_45 (dep := fun _ : Fin N => m + 1) (l :=
        ![j₁, j₂] i) hk,
      AuxNs5079.coeff_eq_lem_45 (dep := fun _ : Fin 2 => m + 1) (l := i) hk]
    simp only [RingHom.coe_coe, AlgHom.coe_restrictScalars', rename_X]
    rfl

private theorem witt_ring_hom_of_mvpoly_lem_5 {S : Type} [CommRing S] [Algebra K S]
    (z : aux_sym_3628 p (Fin N) (MvPolynomial (aux_sym_384 fun _ : Fin N => m + 1) S)) (l : Fin N) :
    WittVector.map constantCoeff (auxDef_2359 p K S m j₁ j₂ z l) =
      WittVector.map (C : S →+* AuxStruct4 S fun _ : Fin N => m + 1) (WittVector.map constantCoeff (z l)) +
        auxDef_12839 p S m j₁ j₂ l := by
  simp only [auxDef_2359, Pi.add_apply, aux_sym_3628.map]
  rw [map_add]
  congr 1
  ext k
  simp [WittVector.map_coeff, mapAlgHom_apply, constantCoeff_map]

private theorem coeff_of_mvpoly_lem_17 {S : Type} [CommRing S] [Algebra K S]
    (z : aux_sym_3628 p (Fin N) (MvPolynomial (aux_sym_384 fun _ : Fin N => m + 1) S)) (t : S)
    (hz : ∀ v : aux_sym_384 (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v)
    (v : aux_sym_384 fun _ : Fin N => m + 1) (h1 : v.1.1 ≠ j₁) (h2 : v.1.1 ≠ j₂) :
    (auxDef_2359 p K S m j₁ j₂ z v.1.1).coeff v.1.2 =
      C ((C t : AuxStruct4 S fun _ : Fin N => m + 1) ^ ((m + 1) * p ^ v.1.2)) * X v := by
  have h0 : auxDef_12839 p S m j₁ j₂ v.1.1 = 0 := by
    simp only [auxDef_12839]
    exact if_neg (not_or.2 ⟨h1, h2⟩)
  simp only [auxDef_2359, Pi.add_apply, aux_sym_3628.map]
  rw [h0, map_zero, add_zero, WittVector.map_coeff, hz v h1 h2]
  simp [mapAlgHom_apply]
end Extract

theorem aux_lem_8457 : wittMvpolyPrimeDef_57 := by
  intro p _ K _ S _ _ N m j₁ j₂ aux_sym_8036 P b hb aux_sym_2099 u t z aux_sym_10234 hz2 hz I
  have h_step_21560 : WittVector.map constantCoeff (z j₂) = u 1 := by
    rw [hz2]
    ext k
    simp [WittVector.map_coeff]
  have hE := coeff_of_witt_mvpoly_lem_6 (S := AuxStruct4 S fun _ : Fin N => m + 1) aux_sym_8036 P b hb aux_sym_2099
    (wittRingHomDef_9 p S m j₁ j₂ u) (C t) (auxDef_2359 p K S m j₁ j₂ z)
    (by rw [witt_ring_hom_of_mvpoly_lem_5, aux_sym_10234]; simp [wittRingHomDef_9])
    (by rw [witt_ring_hom_of_mvpoly_lem_5, h_step_21560]; simp [wittRingHomDef_9])
    (fun v h1 h2 => coeff_of_mvpoly_lem_17 z t hz v h1 h2)
  rw [← coeff_finsupp_of_mvpoly_lem_3 z P b I, hE, ← map_pow, coeff_C_mul, coeff_finsupp_of_witt_lem aux_sym_8036 u I]

end aux_sym_4781.AuxNs4098
