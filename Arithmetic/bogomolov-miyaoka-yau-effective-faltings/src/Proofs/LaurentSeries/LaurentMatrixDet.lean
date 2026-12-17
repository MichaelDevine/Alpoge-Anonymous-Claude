import Proofs.General.AuxDefs43
import Proofs.LaurentSeries.LaurentSubmoduleRingHom2
import Proofs.LaurentSeries.LaurentSubmoduleAlgHom2

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_9444

open AuxStruct209

def AuxNs817 {A : Type} [CommRing A] (p : ℕ) (x : A⸨X⸩) : Prop := ∀ n < -(p : ℤ), x.coeff n = 0

section AuxNs6116

variable {A : Type} [CommRing A] {p q : ℕ} {x y : A⸨X⸩}

theorem AuxNs817.mono (h : AuxNs817 p x) (hpq : p ≤ q) : AuxNs817 q x :=
  fun n hn => h n (by omega)

theorem AuxNs817.add (hx : AuxNs817 p x) (hy : AuxNs817 p y) : AuxNs817 p (x + y) :=
  fun n hn => by rw [HahnSeries.coeff_add, hx n hn, hy n hn, add_zero]

theorem AuxNs817.aux_sym_60 (hx : AuxNs817 p x) (hy : AuxNs817 p y) : AuxNs817 p (x - y) :=
  fun n hn => by rw [HahnSeries.coeff_sub, hx n hn, hy n hn, sub_zero]

theorem AuxNs817.aux_sym_39 {α : Type} (s : Finset α) (f : α → A⸨X⸩) (h : ∀ i ∈ s, AuxNs817 p (f i)) :
    AuxNs817 p (∑ i ∈ s, f i) :=
  fun n hn => by rw [HahnSeries.coeff_sum]; exact Finset.sum_eq_zero fun i hi => h i hi n hn

theorem AuxNs817.mul (hx : AuxNs817 p x) (hy : AuxNs817 q y) : AuxNs817 (p + q) (x * y) := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun aux_sym_9412 hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : aux_sym_9412.1 < -(p : ℤ)
  · rw [hx _ h, zero_mul]
  · rw [hy _ (by push_cast at hn; omega), mul_zero]

theorem exists_of_laurent_lem (x : A⸨X⸩) : ∃ p, AuxNs817 p x :=
  ⟨(-x.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

theorem AuxNs817.map {B : Type} [CommRing B] (ρ : A →+* B) (h : AuxNs817 p x) : AuxNs817 p (x.map ρ) :=
  fun n hn => by rw [HahnSeries.map_coeff, h n hn, map_zero]

theorem of_laurent_lem_27 [Nontrivial A] {m : ℕ} {E : A⸨X⸩} (hE : AuxNs2916 m E)
    (h : AuxNs817 (m + q) (E * y)) : AuxNs817 q y := by
  intro n hn
  by_contra aux_sym_8036
  have hy0 : y ≠ 0 := fun h0 => aux_sym_8036 (by rw [h0, HahnSeries.coeff_zero])
  have h_step_4308 : E ≠ 0 := fun h0 => by
    have := hE.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact zero_ne_one this
  have h_step_45124 : E.order = -(m : ℤ) := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [hE.1]; exact one_ne_zero)) ?_
    by_contra hlt
    exact (HahnSeries.coeff_order_eq_zero.not.mpr h_step_4308) (hE.2 _ (lt_of_not_ge hlt))
  have hlead : E.leadingCoeff = 1 := by rw [HahnSeries.leadingCoeff_eq, h_step_45124, hE.1]
  have h_step_32391 : y.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero aux_sym_8036
  have key := HahnSeries.coeff_mul_order_add_order E y
  rw [hlead, one_mul, h _ (by rw [h_step_45124]; push_cast; omega)] at key
  exact HahnSeries.leadingCoeff_ne_zero.mpr hy0 key.symm

end AuxNs6116

section AuxStruct209

variable {A : Type} [CommRing A] {g : ℕ} {C : AuxStruct209 A g}

theorem aux_lem_6163 (hC : C.AuxNs91) (k : ℕ) : AuxNs817 (max k (2 * g)) (C.f k) := by
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [LaurentSubmoduleNs5.coeff_eq_lem_34 hC (LaurentSubmoduleNs5.aux_lem_3467 hC (by omega))]
  split_ifs with h
  · omega
  · rfl

theorem finset_coeff_eq_of_laurent_lem_8 (hC : C.AuxNs91) {p : ℕ} {x : A⸨X⸩} (hx : x ∈ C.ring) (hp : AuxNs817 p x) :
    x = ∑ l ∈ Finset.range (p + 1), x.coeff (-(l : ℤ)) • C.f l := by
  conv_lhs => rw [(LaurentSubmoduleNs5.aux_sym_8543 hC x).1 hx]
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  rw [Function.mem_support] at hl
  exact hl (by rw [hp _ (by omega), zero_smul])

theorem eq_zero_of_laurent_coeff_lem_5 (hC : C.AuxNs91) {p : ℕ} {x : A⸨X⸩} (hx : x ∈ C.ring) (hp : AuxNs817 p x)
    (h0 : ∀ l ≤ p, l ∉ C.aux_sym_7455 → x.coeff (-(l : ℤ)) = 0) : x = 0 := by
  rw [finset_coeff_eq_of_laurent_lem_8 hC hx hp]
  refine Finset.sum_eq_zero fun l hl => ?_
  by_cases hg : l ∈ C.aux_sym_7455
  · rw [hC.zero l hg, smul_zero]
  · rw [h0 l (by simp at hl; omega) hg, zero_smul]

theorem mem_of_laurent_lem_4 (hC : C.AuxNs91) {m : ℕ} {E : A⸨X⸩} (hE : E ∈ C.ring) (hm : AuxNs2916 m E)
    {h : A⸨X⸩} (hh : h ∈ C.ring) : ∃ q ∈ C.ring, AuxNs817 (m + 2 * g) (h - E * q) := by
  obtain ⟨p, hp⟩ := exists_of_laurent_lem h
  induction p generalizing h with
  | zero => exact ⟨0, C.ring.zero_mem, by rw [mul_zero, sub_zero]; exact hp.mono (Nat.zero_le _)⟩
  | succ p ih =>
    by_cases hle : p + 1 ≤ m + 2 * g
    · exact ⟨0, C.ring.zero_mem, by rw [mul_zero, sub_zero]; exact hp.mono hle⟩
    set j := p + 1 - m
    have h_step_42583 : AuxNs2916 (p + 1) (E * C.f j) := by
      have := LaurentSubmoduleNs5.of_laurent_lem_22 hm (LaurentSubmoduleNs5.aux_lem_29748 hC (j := j) (by omega))
      rwa [show m + j = p + 1 by omega] at this
    set c := h.coeff (-((p + 1 : ℕ) : ℤ))
    have hmem : h - c • (E * C.f j) ∈ C.ring :=
      C.ring.sub_mem hh (mem_of_laurent_subalgebra_lem_7 C.ring c (C.ring.mul_mem hE (Algebra.subset_adjoin ⟨j, rfl⟩)))
    have h_step_52772 : AuxNs817 p (h - c • (E * C.f j)) := by
      intro n hn
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
      rcases lt_or_eq_of_le (show n ≤ -((p + 1 : ℕ) : ℤ) by push_cast; omega) with hlt | heq
      · rw [hp n hlt, h_step_42583.2 n hlt, mul_zero, sub_zero]
      · rw [heq, h_step_42583.1, mul_one, sub_self]
    obtain ⟨q, hq, hq'⟩ := ih hmem h_step_52772
    refine ⟨q + c • C.f j, C.ring.add_mem hq (mem_of_laurent_subalgebra_lem_7 C.ring c (Algebra.subset_adjoin ⟨j, rfl⟩)), ?_⟩
    have : h - E * (q + c • C.f j) = h - c • (E * C.f j) - E * q := by
      rw [laurent_alg_hom_eq_lem_5, laurent_alg_hom_eq_lem_5]; ring
    rw [this]; exact hq'

end AuxStruct209


section LinearAlgebra

theorem matrix_det_iff_lem {K J σ : Type} [Field K] [Fintype J] [DecidableEq J] [Finite σ]
    (v : σ → J → K) :
    Submodule.span K (Set.range v) = ⊤ ↔ ∃ e : J → σ, (Matrix.of fun i j => v (e j) i).det ≠ 0 := by
  constructor
  · intro htop
    obtain ⟨κ, a, ha, h_step_26873, hli⟩ := exists_linearIndependent' K v
    have : Finite κ := Finite.of_injective a ha
    let _ : Fintype κ := Fintype.ofFinite κ
    rw [htop] at h_step_26873
    let b := Module.Basis.mk hli h_step_26873.ge
    have hcard : Fintype.card J = Fintype.card κ := by
      rw [← Module.finrank_fintype_fun_eq_card K, Module.finrank_eq_card_basis b]
    let eqv := Fintype.equivOfCardEq hcard
    refine ⟨a ∘ eqv, ?_⟩
    have h_step_21558 : LinearIndependent K (Matrix.of fun i j => v ((a ∘ eqv) j) i).col := by
      have : (Matrix.of fun i j => v ((a ∘ eqv) j) i).col = (v ∘ a) ∘ eqv := by
        funext j i; simp [Matrix.col_apply]
      rw [this]; exact hli.comp eqv eqv.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp h_step_21558)).ne_zero
  · rintro ⟨e, he⟩
    have hli : LinearIndependent K (v ∘ e) := by
      have h := Matrix.linearIndependent_cols_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr he))
      have : (Matrix.of fun i j => v (e j) i).col = v ∘ e := by funext j i; simp [Matrix.col_apply]
      rwa [this] at h
    have htop := hli.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_fintype_fun_eq_card])
    exact eq_top_iff.mpr (htop ▸ Submodule.span_mono (Set.range_comp_subset_range e v))

end LinearAlgebra

section Products

variable {A : Type} [CommRing A] {ι : Type}

def aux_sym_10970 (D : ι → A⸨X⸩) (f : ℕ → A⸨X⸩) (l₀ : ι) (a b : ℕ) : Fin (a + 1) ⊕ (ι × Fin (b + 1)) → A⸨X⸩ :=
  Sum.elim (fun j => D l₀ * f j) fun p => D p.1 * f p.2

def aux_sym_313 (S : Finset ℕ) (P : ℕ) (x : A⸨X⸩) : {i : Fin (P + 1) // (i : ℕ) ∉ S} → A :=
  fun i => x.coeff (-((i : ℕ) : ℤ))

theorem eq_of_laurent_ring_hom_lem_14 {B : Type} [CommRing B] (ρ : A →+* B) (D : ι → A⸨X⸩) (f : ℕ → A⸨X⸩) (l₀ : ι)
    (a b : ℕ) (s : Fin (a + 1) ⊕ (ι × Fin (b + 1))) :
    (aux_sym_10970 D f l₀ a b s).map ρ = aux_sym_10970 (fun l => (D l).map ρ) (fun j => (f j).map ρ) l₀ a b s := by
  rcases s with j | ⟨l, k⟩ <;> exact map_mul (BaseChange.aux_sym_367 ρ) _ _

def laurentLinearMapFinsetDef (K : Type) [Field K] (S : Finset ℕ) (P : ℕ) :
    K⸨X⸩ →ₗ[K] ({i : Fin (P + 1) // (i : ℕ) ∉ S} → K) where
  toFun := aux_sym_313 S P
  map_add' x y := by funext i; simp [aux_sym_313]
  map_smul' c x := by funext i; simp [aux_sym_313]

end Products

theorem submodule_ideal_iff_of_laurent_lem {K : Type} [Field K] {g : ℕ} {C : AuxStruct209 K g} (hC : C.AuxNs91) {ι : Type}
    [Fintype ι] (D : ι → K⸨X⸩) (hD : ∀ l, D l ∈ C.ring) (l₀ : ι) {m d : ℕ} (hm : AuxNs2916 m (D l₀))
    (hd : ∀ l, AuxNs817 d (D l)) :
    Submodule.span K (Set.range fun s =>
      aux_sym_313 C.aux_sym_7455 (m + (d + (m + 2 * g))) (aux_sym_10970 D C.f l₀ (d + (m + 2 * g)) (m + 2 * g) s)) = ⊤ ↔
    Ideal.span (Set.range fun l => (⟨D l, hD l⟩ : C.ring)) = ⊤ := by
  classical
  set aux_sym_7932 := m + 2 * g with h_step_33515
  set aux_sym_5953 := d + aux_sym_7932 with h_step_2971
  set P := m + aux_sym_5953 with hP
  have h_step_47110 : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have h_step_5778 : ∀ s, aux_sym_10970 D C.f l₀ aux_sym_5953 aux_sym_7932 s ∈ C.ring := by
    rintro (j | ⟨l, k⟩)
    · exact C.ring.mul_mem (hD l₀) (h_step_47110 _)
    · exact C.ring.mul_mem (hD l) (h_step_47110 _)
  have h_step_28639 : ∀ s, AuxNs817 P (aux_sym_10970 D C.f l₀ aux_sym_5953 aux_sym_7932 s) := by
    rintro (j | ⟨l, k⟩)
    · refine ((show AuxNs817 m (D l₀) from hm.2).mul (aux_lem_6163 hC j)).mono ?_
      have := j.2
      have : max (j : ℕ) (2 * g) ≤ aux_sym_5953 := max_le (by omega) (by omega)
      omega
    · refine ((hd l).mul (aux_lem_6163 hC k)).mono ?_
      have := k.2
      have : max (k : ℕ) (2 * g) ≤ aux_sym_7932 := max_le (by omega) (by omega)
      omega
  constructor
  · intro htop
    have h1 : laurentLinearMapFinsetDef K C.aux_sym_7455 P 1 ∈ Submodule.span K
        (Set.range fun s => aux_sym_313 C.aux_sym_7455 P (aux_sym_10970 D C.f l₀ aux_sym_5953 aux_sym_7932 s)) := by
      rw [htop]; exact Submodule.mem_top
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h1
    have hy0 : (1 : K⸨X⸩) - ∑ s, a s • aux_sym_10970 D C.f l₀ aux_sym_5953 aux_sym_7932 s = 0 := by
      refine eq_zero_of_laurent_coeff_lem_5 hC (p := P) ?_ ?_ ?_
      · exact C.ring.sub_mem C.ring.one_mem
          (C.ring.sum_mem fun s _ => mem_of_laurent_subalgebra_lem_7 C.ring _ (h_step_5778 s))
      · refine AuxNs817.aux_sym_60 (fun n hn => ?_) (AuxNs817.aux_sym_39 _ _ fun s _ n hn => ?_)
        · have h : n ≠ 0 := by omega
          simp [HahnSeries.coeff_one, h]
        · rw [HahnSeries.coeff_smul, h_step_28639 s n hn, smul_zero]
      · intro l hl hg
        have := congrFun ha ⟨⟨l, by omega⟩, hg⟩
        simp only [Finset.sum_apply, Pi.smul_apply, laurentLinearMapFinsetDef, LinearMap.coe_mk, AddHom.coe_mk, aux_sym_313,
          smul_eq_mul] at this
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
        simp only [HahnSeries.coeff_smul, smul_eq_mul]
        rw [this, sub_self]
    have aux_sym_3753 : (1 : C.ring) = ∑ s, algebraMap K C.ring (a s) * ⟨_, h_step_5778 s⟩ := by
      apply Subtype.ext
      rw [Subalgebra.coe_one, AddSubmonoidClass.coe_finsetSum]
      refine (sub_eq_zero.mp hy0).trans (Finset.sum_congr rfl fun s _ => ?_)
      rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, laurent_alg_hom_eq_lem_5]
    rw [Ideal.eq_top_iff_one, aux_sym_3753]
    refine Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ ?_
    rcases s with j | ⟨l, k⟩
    · have : (⟨aux_sym_10970 D C.f l₀ aux_sym_5953 aux_sym_7932 (Sum.inl j), h_step_5778 _⟩ : C.ring) =
          ⟨D l₀, hD l₀⟩ * ⟨C.f j, h_step_47110 j⟩ := Subtype.ext rfl
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l₀, rfl⟩)
    · have : (⟨aux_sym_10970 D C.f l₀ aux_sym_5953 aux_sym_7932 (Sum.inr (l, k)), h_step_5778 _⟩ : C.ring) =
          ⟨D l, hD l⟩ * ⟨C.f k, h_step_47110 k⟩ := Subtype.ext rfl
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)
  · intro htop
    have h_step_26873 : ∀ x ∈ C.ring, AuxNs817 P x →
        x ∈ Submodule.span K (Set.range (aux_sym_10970 D C.f l₀ aux_sym_5953 aux_sym_7932)) := by
      intro x hx hxp
      have hxI : (⟨x, hx⟩ : C.ring) ∈ Ideal.span (Set.range fun l => (⟨D l, hD l⟩ : C.ring)) :=
        by rw [htop]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hxI
      have hc' : x = ∑ l, (c l : K⸨X⸩) * D l := by
        have := congrArg Subtype.val hc
        rw [AddSubmonoidClass.coe_finsetSum] at this
        exact this.symm
      choose q hq hqp using fun l => mem_of_laurent_lem_4 hC (hD l₀) hm (c l).2
      set Q := ∑ l, q l * D l with h_step_49587
      have h_step_54247 : x = D l₀ * Q + ∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l := by
        rw [hc', h_step_49587, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      have h_step_26250 : ∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l ∈
          Submodule.span K (Set.range (aux_sym_10970 D C.f l₀ aux_sym_5953 aux_sym_7932)) := by
        refine Submodule.sum_mem _ fun l _ => ?_
        have hr := finset_coeff_eq_of_laurent_lem_8 hC (C.ring.sub_mem (c l).2 (C.ring.mul_mem (hD l₀) (hq l))) (hqp l)
        rw [hr, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
        refine Submodule.sum_mem _ fun k _ => ?_
        have : ((c l : K⸨X⸩) - D l₀ * q l).coeff (-((k : ℕ) : ℤ)) • C.f k * D l =
            ((c l : K⸨X⸩) - D l₀ * q l).coeff (-((k : ℕ) : ℤ)) • aux_sym_10970 D C.f l₀ aux_sym_5953 aux_sym_7932 (Sum.inr (l, k)) := by
          simp only [aux_sym_10970, Sum.elim_inr]
          rw [laurent_alg_hom_eq_lem_5, laurent_alg_hom_eq_lem_5]; ring
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
      have h_step_54122 : AuxNs817 (d + aux_sym_7932) (∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l) :=
        AuxNs817.aux_sym_39 _ _ fun l _ => ((hqp l).mul (hd l)).mono (by omega)
      have h_step_56023 : Q ∈ C.ring := C.ring.sum_mem fun l _ => C.ring.mul_mem (hq l) (hD l)
      have h_step_48807 : AuxNs817 aux_sym_5953 Q := by
        refine of_laurent_lem_27 hm ?_
        have : D l₀ * Q = x - ∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l := by
          rw [h_step_54247]; ring
        rw [this]
        exact hxp.aux_sym_60 (h_step_54122.mono (by omega))
      rw [h_step_54247]
      refine Submodule.add_mem _ ?_ h_step_26250
      rw [finset_coeff_eq_of_laurent_lem_8 hC h_step_56023 h_step_48807, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Submodule.sum_mem _ fun j _ => ?_
      have : D l₀ * (Q.coeff (-((j : ℕ) : ℤ)) • C.f j) =
          Q.coeff (-((j : ℕ) : ℤ)) • aux_sym_10970 D C.f l₀ aux_sym_5953 aux_sym_7932 (Sum.inl j) := by
        simp only [aux_sym_10970, Sum.elim_inl]
        rw [laurent_alg_hom_eq_lem_5, laurent_alg_hom_eq_lem_5]; ring
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    rw [eq_top_iff, ← (Pi.basisFun K _).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hfi := Submodule.apply_mem_span_image_of_mem_span (laurentLinearMapFinsetDef K C.aux_sym_7455 P)
      (h_step_26873 (C.f i) (h_step_47110 _) ((aux_lem_6163 hC i).mono (max_le (by have := i.1.2; omega) (by omega))))
    rw [← Set.range_comp] at hfi
    have aux_sym_8282 : laurentLinearMapFinsetDef K C.aux_sym_7455 P (C.f i) = Pi.basisFun K _ i := by
      funext i'
      simp only [Pi.basisFun_apply, laurentLinearMapFinsetDef, LinearMap.coe_mk, AddHom.coe_mk, aux_sym_313]
      rw [LaurentSubmoduleNs5.coeff_eq_lem_34 hC i'.2, Pi.single_apply]
      congr 1
      exact propext ⟨fun h => Subtype.ext (Fin.ext h), fun h => by rw [h]⟩
    rw [← aux_sym_8282]
    exact hfi

theorem ideal_ring_hom_iff_of_laurent_lem {R : Type} [CommRing R] {g : ℕ} {C : AuxStruct209 R g} (hC : C.AuxNs91) {ι : Type}
    [Fintype ι] (D : ι → R⸨X⸩) (hD : ∀ l, D l ∈ C.ring) (l₀ : ι) {m : ℕ} (hm : AuxNs2916 m (D l₀)) :
    ∃ (r : ℕ) (δ : Fin r → R), ∀ (L : Type) [Field L] (ρ : R →+* L), (∃ k, ρ (δ k) ≠ 0) ↔
      Ideal.span (Set.range fun l =>
        (⟨(D l).map ρ, BaseChange.mem_of_laurent_ring_hom_lem_4 ρ (hD l)⟩ : (C.map ρ).ring)) = ⊤ := by
  classical
  choose p hp using fun l => exists_of_laurent_lem (D l)
  set d := ∑ l, p l
  have hd : ∀ l, AuxNs817 d (D l) := fun l =>
    (hp l).mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  set aux_sym_7932 := m + 2 * g
  set aux_sym_5953 := d + aux_sym_7932
  set P := m + aux_sym_5953
  let M : ({i : Fin (P + 1) // (i : ℕ) ∉ C.aux_sym_7455} → Fin (aux_sym_5953 + 1) ⊕ (ι × Fin (aux_sym_7932 + 1))) →
      Matrix {i : Fin (P + 1) // (i : ℕ) ∉ C.aux_sym_7455} {i : Fin (P + 1) // (i : ℕ) ∉ C.aux_sym_7455} R :=
    fun e => Matrix.of fun i j => aux_sym_313 C.aux_sym_7455 P (aux_sym_10970 D C.f l₀ aux_sym_5953 aux_sym_7932 (e j)) i
  refine ⟨Fintype.card _, fun k => (M ((Fintype.equivFin _).symm k)).det, fun L _ ρ => ?_⟩
  have h_step_49257 : AuxNs2916 m ((D l₀).map ρ) :=
    ⟨by rw [HahnSeries.map_coeff, hm.1, map_one], fun n hn => by rw [HahnSeries.map_coeff, hm.2 n hn, map_zero]⟩
  rw [← submodule_ideal_iff_of_laurent_lem (BaseChange.of_ring_hom_lem_37 ρ hC) (fun l => (D l).map ρ) _ l₀ h_step_49257
    (fun l => (hd l).map ρ)]
  change (∃ k, _) ↔ Submodule.span L (Set.range fun s => aux_sym_313 C.aux_sym_7455 P
    (aux_sym_10970 (fun l => (D l).map ρ) (fun j => (C.f j).map ρ) l₀ aux_sym_5953 aux_sym_7932 s)) = ⊤
  rw [matrix_det_iff_lem]
  have key : ∀ e, ρ (M e).det = (Matrix.of fun i j => aux_sym_313 C.aux_sym_7455 P
      (aux_sym_10970 (fun l => (D l).map ρ) (fun j => (C.f j).map ρ) l₀ aux_sym_5953 aux_sym_7932 (e j)) i).det := by
    intro e
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M, aux_sym_313]
    rw [← HahnSeries.map_coeff, eq_of_laurent_ring_hom_lem_14]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, (key _) ▸ hk⟩
  · rintro ⟨e, he⟩
    refine ⟨Fintype.equivFin _ e, ?_⟩
    show ρ (M ((Fintype.equivFin _).symm (Fintype.equivFin _ e))).det ≠ 0
    rw [Equiv.symm_apply_apply, key]
    exact he

end aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_9444
