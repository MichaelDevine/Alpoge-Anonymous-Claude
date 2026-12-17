module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly112

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open Module IntermediateField Finset Polynomial

namespace AuxNs6899

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {ι : Type} [DecidableEq ι]
  {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)} (Y : AuxNs447 P)

theorem aeval_injective_lem_2 : Function.Injective (aeval (R := k) (AdjoinSimple.gen k 𝓑.t)) := by
  intro p q hpq
  apply transcendental_iff_injective.mp 𝓑.transcendental
  have := congrArg (k⟮𝓑.t⟯).val hpq
  simpa [← aeval_algHom_apply] using this

theorem lin_indep_lem_64 (N : ℕ) :
    LinearIndependent k fun n : Fin N => (AdjoinSimple.gen k 𝓑.t) ^ (n : ℕ) := by
  have h := (Polynomial.basisMonomials k).linearIndependent.map'
    (aeval (AdjoinSimple.gen k 𝓑.t)).toLinearMap (LinearMap.ker_eq_bot.mpr aeval_injective_lem_2)
  have h' := h.comp (fun n : Fin N => (n : ℕ)) Fin.val_injective
  convert h' using 1
  ext n
  simp

theorem lin_indep_lem_28 (N : ℕ) :
    LinearIndependent k fun q : Fin N × Fin (𝓑.m + 1) => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2 := by
  have h := linearIndependent_smul (lin_indep_lem_64 (𝓑 := 𝓑) N) 𝓑.ω.linearIndependent
  convert h using 1
  ext q
  simp [Algebra.smul_def]

def aux_sym_271 : Y.E := Y.y 𝓑.t

theorem aux_eq_zero_lem_11 (a : Fin (𝓑.m + 1) → P.L[X])
    (h : ∑ l, aeval (aux_sym_271 Y) (a l) * Y.y (𝓑.ω l) = 0) (l : Fin (𝓑.m + 1)) : a l = 0 := by
  set N := (univ.sup fun l => (a l).natDegree) + 1
  have hN : ∀ l, (a l).natDegree < N := fun l =>
    Nat.lt_succ_of_le (le_sup (f := fun l => (a l).natDegree) (mem_univ l))
  let v : Fin N × Fin (𝓑.m + 1) → K := fun q => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2
  have aux_sym_6589 : LinearIndependent P.L (Y.y ∘ v) := by
    have h1 := Y.independent _ (v ∘ finProdFinEquiv.symm)
      ((lin_indep_lem_28 N).comp _ finProdFinEquiv.symm.injective)
    have h2 := h1.comp _ finProdFinEquiv.injective
    convert h2 using 1
    ext q
    simp
  have hsum : ∑ q, (a q.2).coeff q.1 • (Y.y ∘ v) q = 0 := by
    rw [← h, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun l _ => ?_
    rw [aeval_eq_sum_range' (hN l), sum_mul,
      ← Fin.sum_univ_eq_sum_range (fun n => (a l).coeff n • aux_sym_271 Y ^ n * Y.y (𝓑.ω l)) N]
    refine sum_congr rfl fun n _ => ?_
    simp [v, aux_sym_271]
  ext n
  by_cases hn : n < N
  · simpa using Fintype.linearIndependent_iff.mp aux_sym_6589 _ hsum (⟨n, hn⟩, l)
  · simp [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hN l) (not_lt.mp hn))]

def AuxNs1237 (f : Y.E) : Prop :=
  ∃ a : Fin (𝓑.m + 1) → P.L[X], f = ∑ l, aeval (aux_sym_271 Y) (a l) * Y.y (𝓑.ω l)

variable {Y}

theorem AuxNs1237.add {f g : Y.E} (hf : AuxNs1237 Y f) (hg : AuxNs1237 Y g) :
    AuxNs1237 Y (f + g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  exact ⟨a + b, by simp [add_mul, sum_add_distrib]⟩

theorem AuxNs1237.aeval_of_poly_lem_7 {f : Y.E} (hf : AuxNs1237 Y f) (h : P.L[X]) :
    AuxNs1237 Y (aeval (aux_sym_271 Y) h * f) := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨fun l => h * a l, by simp [mul_sum, mul_assoc]⟩

theorem AuxNs1237.aux_sym_39 {α : Type} (s : Finset α) {f : α → Y.E} (hf : ∀ i ∈ s, AuxNs1237 Y (f i)) :
    AuxNs1237 Y (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => AuxNs1237.add) ⟨0, by simp⟩ hf

theorem aux_eq_lem_11275 : Y.y (𝓑.ω 0) = 1 := by
  rw [𝓑.fld_2087]
  simp

theorem aeval_of_poly_lem_12 (h : P.L[X]) : AuxNs1237 Y (aeval (aux_sym_271 Y) h) :=
  ⟨Pi.single 0 h, by simp [Pi.single_apply, apply_ite (aeval (aux_sym_271 Y)), ite_mul, aux_eq_lem_11275]⟩

theorem aux_lem_17779 (l : Fin (𝓑.m + 1)) : AuxNs1237 Y (Y.y (𝓑.ω l)) :=
  ⟨Pi.single l 1, by simp [Pi.single_apply]⟩

theorem alg_hom_aeval_eq_of_poly_lem_4 (q : k[X]) : Y.y (aeval 𝓑.t q) = aeval (aux_sym_271 Y) (q.map (algebraMap k P.L)) := by
  rw [aeval_map_algebraMap, ← aeval_algHom_apply]
  rfl

theorem alg_hom_aeval_lem (l l' : Fin (𝓑.m + 1)) : Y.y (𝓑.ω l) * Y.y (𝓑.ω l') =
    ∑ a, aeval (aux_sym_271 Y) ((𝓑.table l l' a).map (algebraMap k P.L)) * Y.y (𝓑.ω a) := by
  rw [← map_mul, 𝓑.mul_eq, map_sum]
  simp [alg_hom_aeval_eq_of_poly_lem_4]

theorem AuxNs1237.mul {f g : Y.E} (hf : AuxNs1237 Y f) (hg : AuxNs1237 Y g) :
    AuxNs1237 Y (f * g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  rw [sum_mul_sum]
  refine AuxNs1237.aux_sym_39 _ fun l _ => AuxNs1237.aux_sym_39 _ fun l' _ => ?_
  have : aeval (aux_sym_271 Y) (a l) * Y.y (𝓑.ω l) * (aeval (aux_sym_271 Y) (b l') * Y.y (𝓑.ω l')) =
      aeval (aux_sym_271 Y) (a l * b l') * (Y.y (𝓑.ω l) * Y.y (𝓑.ω l')) := by
    rw [map_mul]; ring
  rw [this, alg_hom_aeval_lem]
  exact (AuxNs1237.aux_sym_39 _ fun a _ => (aux_lem_17779 a).aeval_of_poly_lem_7 _).aeval_of_poly_lem_7 _

theorem aeval_eq_of_poly_lem_57 (j : 𝓑.AuxNs73 ⊕ ι) (h : P.L[X]) : ∃ h' : P.L[X], Y.pd j (aeval (aux_sym_271 Y) h) = aeval (aux_sym_271 Y) h' := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', by simp [hp', hq']⟩
  | monomial n c =>
    refine ⟨monomial n (P.pd j c), ?_⟩
    have hU : Y.pd j (aux_sym_271 Y) = 0 := Y.fld_897 j _
    simp [aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, hU, Y.alg_hom_fld_35, mul_comm]

theorem AuxNs1237.aux_decl_266 {f : Y.E} (hf : AuxNs1237 Y f) (j : 𝓑.AuxNs73 ⊕ ι) : AuxNs1237 Y (Y.pd j f) := by
  obtain ⟨a, rfl⟩ := hf
  rw [map_sum]
  refine AuxNs1237.aux_sym_39 _ fun l _ => ?_
  obtain ⟨h', hh'⟩ := aeval_eq_of_poly_lem_57 (Y := Y) j (a l)
  rw [Derivation.leibniz, Y.fld_897, smul_zero, zero_add, hh', smul_eq_mul, mul_comm]
  exact (aux_lem_17779 l).aeval_of_poly_lem_7 _

variable (Y) in
def aux_decl_46 (e : ℕ) : Subalgebra P.L Y.E where
  carrier := {f | ∃ h : P.L[X], h.eval (e : P.L) ≠ 0 ∧ AuxNs1237 Y (aeval (aux_sym_271 Y) h * f)}
  mul_mem' := by
    rintro f g ⟨h, hh, hf⟩ ⟨h', hh', hg⟩
    refine ⟨h * h', by simp [hh, hh'], ?_⟩
    have := hf.mul hg
    rwa [map_mul, mul_mul_mul_comm]
  add_mem' := by
    rintro f g ⟨h, hh, hf⟩ ⟨h', hh', hg⟩
    refine ⟨h * h', by simp [hh, hh'], ?_⟩
    have := (hf.aeval_of_poly_lem_7 h').add (hg.aeval_of_poly_lem_7 h)
    convert this using 1
    simp only [map_mul]
    ring
  algebraMap_mem' c := ⟨1, by simp, by simpa using aeval_of_poly_lem_12 (Y := Y) (C c)⟩

theorem AuxNs1237.aux_sym_60 {f g : Y.E} (hf : AuxNs1237 Y f) (hg : AuxNs1237 Y g) :
    AuxNs1237 Y (f - g) := by
  have := hf.add (hg.aeval_of_poly_lem_7 (-1))
  simpa [sub_eq_add_neg] using this

theorem aux_mem_lem_2272 {e : ℕ} {f : Y.E} (hf : AuxNs1237 Y f) : f ∈ aux_decl_46 Y e :=
  ⟨1, by simp, by simpa using hf⟩

theorem aux_mem_lem_892 {e : ℕ} (j : 𝓑.AuxNs73 ⊕ ι) {f : Y.E} (hf : f ∈ aux_decl_46 Y e) : Y.pd j f ∈ aux_decl_46 Y e := by
  obtain ⟨h, hh, hb⟩ := hf
  obtain ⟨h', hh'⟩ := aeval_eq_of_poly_lem_57 (Y := Y) j h
  refine ⟨h * h, by simp [hh], ?_⟩
  have := ((hb.aux_decl_266 j).aeval_of_poly_lem_7 h).aux_sym_60 (hb.aeval_of_poly_lem_7 h')
  convert this using 1
  rw [Derivation.leibniz, hh', smul_eq_mul, smul_eq_mul, map_mul]
  ring

variable (Y) in
def auxDef_7097 (e : ℕ) : aux_decl_46 Y e := ⟨aux_sym_271 Y, aux_mem_lem_2272 (by simpa using aeval_of_poly_lem_12 (Y := Y) X)⟩

variable (Y) in
def auxDef_3185 (e : ℕ) (l : Fin (𝓑.m + 1)) : aux_decl_46 Y e := ⟨Y.y (𝓑.ω l), aux_mem_lem_2272 (aux_lem_17779 l)⟩

theorem aeval_eq_lem_38 {e : ℕ} (q : P.L[X]) : ((aeval (auxDef_7097 Y e) q : aux_decl_46 Y e) : Y.E) = aeval (aux_sym_271 Y) q :=
  (aeval_algHom_apply (aux_decl_46 Y e).val (auxDef_7097 Y e) q).symm.trans rfl

variable (Y) in
def auxDef_7928 (e : ℕ) : Ideal (aux_decl_46 Y e) := Ideal.span {auxDef_7097 Y e - (e : aux_decl_46 Y e)}

variable (Y) in
abbrev auxDef_3152 (e : ℕ) : Type := aux_decl_46 Y e ⧸ auxDef_7928 Y e

variable (Y) in
def reduce (e : ℕ) : aux_decl_46 Y e →ₐ[P.L] auxDef_3152 Y e := Ideal.Quotient.mkₐ P.L (auxDef_7928 Y e)

theorem aux_eq_lem_6646 (e : ℕ) : reduce Y e (auxDef_7097 Y e) = (e : auxDef_3152 Y e) := by
  have h : reduce Y e (auxDef_7097 Y e - (e : aux_decl_46 Y e)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_sub, map_natCast, sub_eq_zero] at h
  exact h

theorem alg_hom_aeval_eq_of_poly_lem_5 (e : ℕ) (q : P.L[X]) :
    reduce Y e (aeval (auxDef_7097 Y e) q) = algebraMap P.L (auxDef_3152 Y e) (q.eval (e : P.L)) := by
  rw [← aeval_algHom_apply, aux_eq_lem_6646, ← map_natCast (algebraMap P.L (auxDef_3152 Y e)),
    aeval_algebraMap_apply, coe_aeval_eq_eval]

variable (Y) in
def auxDef_1739 (e : ℕ) (l : Fin (𝓑.m + 1)) : auxDef_3152 Y e := reduce Y e (auxDef_3185 Y e l)

theorem eval_sum_eq_of_poly_lem_4 (e : ℕ) (x : aux_decl_46 Y e) (a : Fin (𝓑.m + 1) → P.L[X])
    (hx : (x : Y.E) = ∑ l, aeval (aux_sym_271 Y) (a l) * Y.y (𝓑.ω l)) :
    reduce Y e x = ∑ l, (a l).eval (e : P.L) • auxDef_1739 Y e l := by
  have : x = ∑ l, aeval (auxDef_7097 Y e) (a l) * auxDef_3185 Y e l := by
    apply Subtype.ext
    simp [hx, aeval_eq_lem_38, auxDef_3185]
  rw [this, map_sum]
  simp [alg_hom_aeval_eq_of_poly_lem_5, auxDef_1739, Algebra.smul_def]

theorem submodule_le_lem_37 (e : ℕ) : ⊤ ≤ Submodule.span P.L (Set.range (auxDef_1739 Y e)) := by
  rintro z -
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨h, hh, a, ha⟩ := x.2
  have hr := eval_sum_eq_of_poly_lem_4 e (aeval (auxDef_7097 Y e) h * x) a (by simpa [aeval_eq_lem_38] using ha)
  rw [map_mul, alg_hom_aeval_eq_of_poly_lem_5, ← Algebra.smul_def] at hr
  have : Ideal.Quotient.mk _ x = reduce Y e x := rfl
  rw [this, ← inv_smul_smul₀ hh (reduce Y e x), hr]
  exact Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))

theorem lin_indep_lem_22 (e : ℕ) : LinearIndependent P.L (auxDef_1739 Y e) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have hmem : (∑ l, c l • auxDef_3185 Y e l) ∈ auxDef_7928 Y e := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change reduce Y e _ = 0
    simpa [map_sum, map_smul, auxDef_1739] using hc
  obtain ⟨o, ho⟩ := Ideal.mem_span_singleton'.mp hmem
  obtain ⟨h, hh, a, ha⟩ := o.2
  have ho' : (o : Y.E) * (aux_sym_271 Y - e) = ∑ l, c l • Y.y (𝓑.ω l) := by
    simpa [auxDef_7097, auxDef_3185] using congrArg Subtype.val ho
  have hz := aux_eq_zero_lem_11 Y (fun l => h * C (c l) - (X - C (e : P.L)) * a l) (by
    calc _ = aeval (aux_sym_271 Y) h * ((o : Y.E) * (aux_sym_271 Y - e)) -
          (aux_sym_271 Y - e) * (aeval (aux_sym_271 Y) h * o) := by
            rw [ho', ha, mul_sum, mul_sum, ← sum_sub_distrib]
            refine sum_congr rfl fun l _ => ?_
            simp [Algebra.smul_def]
            ring
      _ = 0 := by ring) l
  have := congrArg (eval (e : P.L)) hz
  simpa [hh] using this

variable (Y) in
def aux_sym_975 (e : ℕ) : Basis (Fin (𝓑.m + 1)) P.L (auxDef_3152 Y e) :=
  Basis.mk (lin_indep_lem_22 e) (submodule_le_lem_37 e)

variable (Y) in
def matrixAlgHomDef_3 (e : ℕ) : aux_decl_46 Y e →ₐ[P.L] Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L :=
  (Algebra.leftMulMatrix (aux_sym_975 Y e)).comp (reduce Y e)

theorem aux_eq_lem_14352 (e : ℕ) (l : Fin (𝓑.m + 1)) : aux_sym_975 Y e l = auxDef_1739 Y e l :=
  Basis.mk_apply _ _ _

theorem sum_eq_lem_122 (e : ℕ) (c : Fin (𝓑.m + 1) → P.L) (a : Fin (𝓑.m + 1)) :
    (aux_sym_975 Y e).repr (∑ i, c i • auxDef_1739 Y e i) a = c a := by
  simp_rw [← aux_eq_lem_14352]
  rw [Basis.repr_sum_self]

theorem aux_eq_lem_13794 (e : ℕ) (f : aux_decl_46 Y e) (a b : Fin (𝓑.m + 1)) :
    matrixAlgHomDef_3 Y e f a b = (aux_sym_975 Y e).repr (reduce Y e (f * auxDef_3185 Y e b)) a := by
  simp [matrixAlgHomDef_3, Algebra.leftMulMatrix_eq_repr_mul, aux_eq_lem_14352, auxDef_1739]

theorem aux_eq_lem_2252 (j : 𝓑.AuxNs73 ⊕ ι) (c : P.L) (i : Fin (𝓑.m + 1)) :
    Y.pd j (c • Y.y (𝓑.ω i)) = P.pd j c • Y.y (𝓑.ω i) := by
  rw [Algebra.smul_def, Derivation.leibniz, Y.fld_897, Y.alg_hom_fld_35]
  simp [Algebra.smul_def, mul_comm]

theorem sum_eq_lem_867 (e : ℕ) (j : 𝓑.AuxNs73 ⊕ ι) (x : aux_decl_46 Y e) (c : Fin (𝓑.m + 1) → P.L)
    (hx : reduce Y e x = ∑ i, c i • auxDef_1739 Y e i) :
    reduce Y e ⟨Y.pd j x, aux_mem_lem_892 j x.2⟩ = ∑ i, P.pd j (c i) • auxDef_1739 Y e i := by
  have h0 : x - ∑ i, c i • auxDef_3185 Y e i ∈ auxDef_7928 Y e := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change reduce Y e _ = 0
    simp [map_sum, map_smul, hx, auxDef_1739]
  obtain ⟨o, ho⟩ := Ideal.mem_span_singleton'.mp h0
  have ho' : (o : Y.E) * (aux_sym_271 Y - e) = x - ∑ i, c i • Y.y (𝓑.ω i) := by
    simpa [auxDef_7097, auxDef_3185] using congrArg Subtype.val ho
  have hd := congrArg (Y.pd j) ho'
  have hU : Y.pd j (aux_sym_271 Y - e) = 0 := by simp [aux_sym_271, Y.fld_897]
  rw [Derivation.leibniz, hU, smul_zero, zero_add, map_sub, map_sum, smul_eq_mul] at hd
  simp only [aux_eq_lem_2252] at hd
  have h1 : (⟨Y.pd j x, aux_mem_lem_892 j x.2⟩ : aux_decl_46 Y e) - ∑ i, P.pd j (c i) • auxDef_3185 Y e i =
      ⟨Y.pd j o, aux_mem_lem_892 j o.2⟩ * (auxDef_7097 Y e - e) := by
    apply Subtype.ext
    simp [auxDef_7097, auxDef_3185]
    linear_combination -hd
  have h2 : reduce Y e ((⟨Y.pd j x, aux_mem_lem_892 j x.2⟩ : aux_decl_46 Y e) -
      ∑ i, P.pd j (c i) • auxDef_3185 Y e i) = 0 := by
    rw [h1]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  rw [map_sub, sub_eq_zero, map_sum] at h2
  simpa [auxDef_1739] using h2

theorem aux_eq_lem_5346 (e : ℕ) (j : 𝓑.AuxNs73 ⊕ ι) (f : aux_decl_46 Y e) :
    matrixAlgHomDef_3 Y e ⟨Y.pd j f, aux_mem_lem_892 j f.2⟩ = (matrixAlgHomDef_3 Y e f).map (P.pd j) := by
  ext a b
  rw [Matrix.map_apply, aux_eq_lem_13794, aux_eq_lem_13794]
  set c := fun i => (aux_sym_975 Y e).repr (reduce Y e (f * auxDef_3185 Y e b)) i with h_step_47321
  have hc : reduce Y e (f * auxDef_3185 Y e b) = ∑ i, c i • auxDef_1739 Y e i := by
    conv_lhs => rw [← (aux_sym_975 Y e).sum_repr (reduce Y e (f * auxDef_3185 Y e b))]
    simp [c, aux_eq_lem_14352]
  have hd := sum_eq_lem_867 e j (f * auxDef_3185 Y e b) c hc
  have : (⟨Y.pd j ((f * auxDef_3185 Y e b : aux_decl_46 Y e) : Y.E), aux_mem_lem_892 j (f * auxDef_3185 Y e b).2⟩ :
      aux_decl_46 Y e) = ⟨Y.pd j f, aux_mem_lem_892 j f.2⟩ * auxDef_3185 Y e b :=
    Subtype.ext (by simp [Derivation.leibniz, auxDef_3185, Y.fld_897, mul_comm])
  rw [this] at hd
  rw [hd, sum_eq_lem_122]

theorem aux_ne_zero_lem_1164 (e : ℕ) (p : 𝓑.AuxNs73 ⊕ ι) : (e : P.L) - P.x p 𝓑.t ≠ 0 := by
  intro h
  rw [sub_eq_zero, ← map_natCast (algebraMap k P.L), ← (P.x p).commutes] at h
  apply 𝓑.transcendental
  rw [← (P.x p).toRingHom.injective h]
  exact isAlgebraic_algebraMap _

theorem aeval_eq_lem_103 (p : 𝓑.AuxNs73 ⊕ ι) : Y.aux_sym_350 p = aeval (aux_sym_271 Y) (X - C (P.x p 𝓑.t)) := by
  simp [AuxNs447.aux_sym_350, aux_sym_271]

theorem aux_ne_zero_lem_266 (p : 𝓑.AuxNs73 ⊕ ι) : Y.aux_sym_350 p ≠ 0 := by
  intro h
  rw [aeval_eq_lem_103] at h
  have := aux_eq_zero_lem_11 Y (Pi.single 0 (X - C (P.x p 𝓑.t)))
    (by simpa [Pi.single_apply, apply_ite (aeval (aux_sym_271 Y)), ite_mul, aux_eq_lem_11275] using h) 0
  exact X_sub_C_ne_zero _ (by simpa using this)

theorem sum_eq_lem_520 (p : 𝓑.AuxNs73 ⊕ ι) :
    Y.aux_sym_350 p * Y.kernel p = ∑ l, P.x p (𝓑.dual l) • Y.y (𝓑.ω l) := by
  rw [AuxNs447.kernel, mul_div_cancel₀ _ (aux_ne_zero_lem_266 p)]

theorem aux_mem_lem_2306 (e : ℕ) (p : 𝓑.AuxNs73 ⊕ ι) : Y.kernel p ∈ aux_decl_46 Y e := by
  refine ⟨X - C (P.x p 𝓑.t), by simpa using aux_ne_zero_lem_1164 (P := P) e p, ?_⟩
  rw [← aeval_eq_lem_103, sum_eq_lem_520]
  refine AuxNs1237.aux_sym_39 _ fun l _ => ?_
  rw [Algebra.smul_def, ← aeval_C (aux_sym_271 Y)]
  exact (aux_lem_17779 l).aeval_of_poly_lem_7 _

variable (Y) in
def auxDef_3540 (e : ℕ) (p : 𝓑.AuxNs73 ⊕ ι) : aux_decl_46 Y e := ⟨Y.kernel p, aux_mem_lem_2306 e p⟩

theorem sum_lem_18 (e : ℕ) (p : 𝓑.AuxNs73 ⊕ ι) : reduce Y e (auxDef_3540 Y e p) =
    reduce Y e (((e : P.L) - P.x p 𝓑.t)⁻¹ • ∑ l, P.x p (𝓑.dual l) • auxDef_3185 Y e l) := by
  have h : aeval (auxDef_7097 Y e) (X - C (P.x p 𝓑.t)) * auxDef_3540 Y e p = ∑ l, P.x p (𝓑.dual l) • auxDef_3185 Y e l := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, aeval_eq_lem_38, auxDef_3540, auxDef_3185]
    rw [← aeval_eq_lem_103, sum_eq_lem_520]
    simp
  have h' := congrArg (reduce Y e) h
  rw [map_mul, alg_hom_aeval_eq_of_poly_lem_5, ← Algebra.smul_def] at h'
  rw [map_smul, ← h', smul_smul, eval_sub, eval_X, eval_C,
    inv_mul_cancel₀ (aux_ne_zero_lem_1164 e p), one_smul]

theorem aeval_eq_lem_76 (e : ℕ) (l a b : Fin (𝓑.m + 1)) :
    matrixAlgHomDef_3 Y e (auxDef_3185 Y e l) a b = aeval (e : P.L) (𝓑.table l b a) := by
  rw [aux_eq_lem_13794, eval_sum_eq_of_poly_lem_4 e _ (fun c => (𝓑.table l b c).map (algebraMap k P.L))
    (by simp [auxDef_3185, alg_hom_aeval_lem]), sum_eq_lem_122,
    eval_map_algebraMap]

theorem sum_lem_151 (e : ℕ) (p : 𝓑.AuxNs73 ⊕ ι) : matrixAlgHomDef_3 Y e (auxDef_3540 Y e p) =
    ((e : P.L) - P.x p 𝓑.t)⁻¹ • ∑ l, P.x p (𝓑.dual l) • matrixAlgHomDef_3 Y e (auxDef_3185 Y e l) := by
  have : matrixAlgHomDef_3 Y e (auxDef_3540 Y e p) =
      matrixAlgHomDef_3 Y e (((e : P.L) - P.x p 𝓑.t)⁻¹ • ∑ l, P.x p (𝓑.dual l) • auxDef_3185 Y e l) := by
    simp only [matrixAlgHomDef_3, AlgHom.comp_apply, sum_lem_18]
  rw [this, map_smul, map_sum]
  simp only [map_smul]

theorem aeval_mem_of_poly_lem_3 (e : ℕ) (p : 𝓑.AuxNs73 ⊕ ι) (q : k[X]) : aeval (e : P.L) q ∈ P.aux_sym_60 {p} := by
  rw [← map_natCast (algebraMap k P.L), aeval_algebraMap_apply]
  exact IntermediateField.algebraMap_mem _ _

theorem aux_sym_6316 (p : 𝓑.AuxNs73 ⊕ ι) (f : K) : P.x p f ∈ P.aux_sym_60 {p} :=
  IntermediateField.subset_adjoin k _ (Set.mem_biUnion (Set.mem_singleton p) ⟨f, rfl⟩)

theorem aux_mem_lem_1751 (e : ℕ) (p : 𝓑.AuxNs73 ⊕ ι) (a b : Fin (𝓑.m + 1)) :
    matrixAlgHomDef_3 Y e (auxDef_3540 Y e p) a b ∈ P.aux_sym_60 {p} := by
  rw [sum_lem_151, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  refine mul_mem (inv_mem (sub_mem (IntermediateField.natCast_mem _ _) (aux_sym_6316 p _))) (sum_mem fun l _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul, aeval_eq_lem_76]
  exact mul_mem (aux_sym_6316 p _) (aeval_mem_of_poly_lem_3 e p _)

theorem alg_hom_aeval_eq_of_poly_lem_6 (q : k[X]) :
    algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) q) = aeval 𝓑.t q := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem trace_aeval_eq_lem_4 (l : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l) = aeval (AdjoinSimple.gen k 𝓑.t) (∑ a, 𝓑.table l a a) := by
  rw [Algebra.trace_eq_matrix_trace 𝓑.ω, Matrix.trace, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, 𝓑.mul_eq]
  have : ∑ c, aeval 𝓑.t (𝓑.table l a c) * 𝓑.ω c =
      ∑ c, aeval (AdjoinSimple.gen k 𝓑.t) (𝓑.table l a c) • 𝓑.ω c := by
    refine sum_congr rfl fun c _ => ?_
    rw [Algebra.smul_def, alg_hom_aeval_eq_of_poly_lem_6]
  rw [this, Basis.repr_sum_self]

theorem trace_eq_zero_lem_5 (l : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l) = if l = 0 then ((𝓑.m + 1 : ℕ) : k⟮𝓑.t⟯) else 0 := by
  split_ifs with h
  · subst h
    rw [𝓑.fld_2087, ← map_one (algebraMap k⟮𝓑.t⟯ K), Algebra.trace_algebraMap,
      Module.finrank_eq_card_basis 𝓑.ω]
    simp
  · exact 𝓑.aux_sym_4869 l h

theorem sum_lem_63 (l : Fin (𝓑.m + 1)) :
    ∑ a, 𝓑.table l a a = if l = 0 then ((𝓑.m + 1 : ℕ) : k[X]) else 0 := by
  apply aeval_injective_lem_2 (𝓑 := 𝓑)
  rw [← trace_aeval_eq_lem_4, trace_eq_zero_lem_5]
  split_ifs <;> simp

variable [CharZero k]

theorem aux_eq_lem_13624 : 𝓑.dual 0 * ((𝓑.m + 1 : ℕ) : K) = 1 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have : Algebra.IsSeparable k⟮𝓑.t⟯ K := Algebra.IsSeparable.of_integral _ _
  rw [← sub_eq_zero]
  refine (traceForm_nondegenerate k⟮𝓑.t⟯ K).1 _ fun n => ?_
  have h : Algebra.traceForm k⟮𝓑.t⟯ K (𝓑.dual 0 * ((𝓑.m + 1 : ℕ) : K) - 1) = 0 := by
    refine 𝓑.ω.ext fun l => ?_
    have hc : ((𝓑.m + 1 : ℕ) : K) = algebraMap k⟮𝓑.t⟯ K ((𝓑.m + 1 : ℕ) : k⟮𝓑.t⟯) := by simp
    rw [Algebra.traceForm_apply, LinearMap.zero_apply, sub_mul, one_mul, map_sub, hc,
      mul_assoc, mul_comm, mul_assoc, ← Algebra.smul_def, LinearMap.map_smul,
      𝓑.aux_sym_1202, trace_eq_zero_lem_5]
    split_ifs <;> simp
  exact LinearMap.congr_fun h n

theorem trace_eq_lem_11 (e : ℕ) (p : 𝓑.AuxNs73 ⊕ ι) :
    (matrixAlgHomDef_3 Y e (auxDef_3540 Y e p)).trace = ((e : P.L) - P.x p 𝓑.t)⁻¹ := by
  have h : ∀ l, (matrixAlgHomDef_3 Y e (auxDef_3185 Y e l)).trace = if l = 0 then ((𝓑.m + 1 : ℕ) : P.L) else 0 := by
    intro l
    simp only [Matrix.trace, Matrix.diag_apply, aeval_eq_lem_76]
    rw [← map_sum, sum_lem_63]
    split_ifs <;> simp
  rw [sum_lem_151, Matrix.trace_smul, Matrix.trace_sum]
  have hd : P.x p (𝓑.dual 0) * ((𝓑.m + 1 : ℕ) : P.L) = 1 := by
    rw [← map_natCast (P.x p), ← map_mul, aux_eq_lem_13624, map_one]
  simp only [Matrix.trace_smul, h, smul_eq_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [hd, mul_one]

end AuxNs6899

theorem aux_lem_13647 : AuxNs6899 := by
  intro k K _ _ _ _ 𝓑 ι _ P Y e
  exact ⟨{
    O := AuxNs6899.aux_decl_46 Y e
    mat := AuxNs6899.matrixAlgHomDef_3 Y e
    aux_sym_940 := fun j _ hf => AuxNs6899.aux_mem_lem_892 j hf
    fld_2041 := fun j f => AuxNs6899.aux_eq_lem_5346 e j f
    fld_1873 := fun p => AuxNs6899.aux_mem_lem_2306 e p
    fld_598 := fun p a b => AuxNs6899.aux_mem_lem_1751 e p a b
    trace_fld := fun p => AuxNs6899.trace_eq_lem_11 e p }⟩

end AuxNs3019.AuxNs6255
