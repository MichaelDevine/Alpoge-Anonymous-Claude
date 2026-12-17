import Proofs.WittVector.WittMvpolyIdeal13
import Proofs.WittVector.WittMvpolyFinrankLt
import Proofs.WittVector.WittMvpolyLinearMapEq
import Foundations.WittVector.WittMvpolyPoly2

noncomputable section
namespace aux_sym_4781.AuxNs6450
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section wittIdealPrimeDef
variable {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
  {f : WittVector p (AuxStruct4 K dep)}

omit [Fact p.Prime] in
theorem finsupp_eq_lem_179 (v : aux_sym_384 dep) :
    aux_sym_377 p 1 (Finsupp.single v 1) = (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1 := by
  rw [aux_sym_377, Finsupp.weight_single, one_smul, Pi.one_apply, one_mul, aux_sym_3308]

theorem aux_mem_lem_2339 {t : ℝ} (ht : t ≤ 0) : (1 : AuxStruct4 K dep) ∈ wittIdealPrimeDef p K dep n f t := by
  refine Ideal.subset_span (Submodule.mem_map.2 ⟨1, ?_, by simp⟩)
  rw [aux_iff_lem_1923]
  intro a ha
  have h0 : a = 0 := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.1 ha) (by rw [MvPolynomial.coeff_one, if_neg (Ne.symm h)])
  subst h0
  simpa [aux_sym_377] using ht

theorem aux_mem_lem_465 {t : ℝ} (ht : t ≤ 0) (Q : AuxStruct4 K dep) : Q ∈ wittIdealPrimeDef p K dep n f t := by
  simpa using (wittIdealPrimeDef p K dep n f t).mul_mem_left Q (aux_mem_lem_2339 ht)

theorem aux_le_lem_5385 {s t : ℝ} (h : s ≤ t) : wittIdealPrimeDef p K dep n f t ≤ wittIdealPrimeDef p K dep n f s := by
  unfold wittIdealPrimeDef
  refine Ideal.span_mono (SetLike.coe_subset_coe.2 (Submodule.map_mono fun Q hQ => ?_))
  rw [aux_iff_lem_1923] at hQ ⊢
  exact fun a ha => h.trans (hQ a ha)

theorem aux_le_lem_10347 (s t : ℝ) :
    wittIdealPrimeDef p K dep n f s * wittIdealPrimeDef p K dep n f t ≤ wittIdealPrimeDef p K dep n f (s + t) := by
  unfold wittIdealPrimeDef
  rw [Ideal.span_mul_span']
  refine Ideal.span_mono ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨A * B, aux_mem_lem_766 hA hB, by simp⟩

theorem coeff_mem_lem_25 {j : ℕ} (hj : j < n) :
    f.coeff j ∈ wittIdealPrimeDef p K dep n f ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  refine Ideal.subset_span (Submodule.mem_map.2
    ⟨(X (⟨((), j), hj⟩ : aux_sym_384 (fun _ : Unit => n)) : AuxStruct4 K (fun _ : Unit => n)), ?_,
    by rw [AlgHom.toLinearMap_apply]; exact aux_lem_23598 _ _⟩)
  rw [aux_iff_lem_1923]
  intro a ha
  erw [support_X, Finset.mem_singleton] at ha
  subst ha
  exact (finsupp_eq_lem_179 (p := p) (dep := fun _ : Unit => n)
      (⟨((), j), hj⟩ : aux_sym_384 (fun _ : Unit => n))).ge

variable (p K dep n f) in
def coeffDef_4 (t : ℝ) : AddSubgroup (AuxStruct4 (AuxStruct4 K dep) dep) where
  carrier := {G | ∀ J : aux_sym_87 dep, G.coeff J ∈ wittIdealPrimeDef p K dep n f (t - aux_sym_377 p 1 J)}
  zero_mem' := by
    intro J
    rw [show (0 : AuxStruct4 (AuxStruct4 K dep) dep).coeff J = 0 from map_zero (lcoeff (AuxStruct4 K dep) J)]
    exact zero_mem _
  add_mem' := by
    intro G H hG hH J
    rw [show (G + H).coeff J = G.coeff J + H.coeff J from map_add (lcoeff (AuxStruct4 K dep) J) G H]
    exact add_mem (hG J) (hH J)
  neg_mem' := by
    intro G hG J
    rw [show (-G).coeff J = -G.coeff J from map_neg (lcoeff (AuxStruct4 K dep) J) G]
    exact neg_mem (hG J)

theorem coeff_iff_lem_9 {t : ℝ} {G : AuxStruct4 (AuxStruct4 K dep) dep} :
    G ∈ coeffDef_4 p K dep n f t ↔ ∀ J : aux_sym_87 dep, G.coeff J ∈ wittIdealPrimeDef p K dep n f (t - aux_sym_377 p 1 J) :=
        Iff.rfl

theorem aux_mem_lem_1506 {t : ℝ} (ht : t ≤ 0)
    (G : AuxStruct4 (AuxStruct4 K dep) dep) : G ∈ coeffDef_4 p K dep n f t :=
  coeff_iff_lem_9.2 fun J => aux_mem_lem_465
    (by linarith [aux_le_lem_931 (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) J]) _

theorem aux_le_lem_6742 {s t : ℝ} (h : s ≤ t) : coeffDef_4 p K dep n f t ≤ coeffDef_4 p K dep n f s :=
  fun _ hG => coeff_iff_lem_9.2 fun J => aux_le_lem_5385 (by linarith) (coeff_iff_lem_9.1 hG J)

theorem aux_mem_lem_1868 {s t : ℝ} {G H : AuxStruct4 (AuxStruct4 K dep) dep} (hG : G ∈ coeffDef_4 p K dep n f s)
    (hH : H ∈ coeffDef_4 p K dep n f t) : G * H ∈ coeffDef_4 p K dep n f (s + t) := by
  classical
  rw [coeff_iff_lem_9]
  intro J
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun x hx => ?_
  have aux_sym_5952 : x.1 + x.2 = J := by simpa using hx
  have hd : s + t - aux_sym_377 p 1 J = (s - aux_sym_377 p 1 x.1) + (t - aux_sym_377 p 1 x.2) := by
    rw [← aux_sym_5952, aux_lem_25787]
    ring
  rw [hd]
  exact aux_le_lem_10347 _ _ (Ideal.mul_mem_mul (coeff_iff_lem_9.1 hG x.1) (coeff_iff_lem_9.1 hH x.2))

theorem aux_mem_lem_2326 {t : ℝ} {G : AuxStruct4 (AuxStruct4 K dep) dep} (hG : G ∈ coeffDef_4 p K dep n f t) (k : ℕ) :
    G ^ k ∈ coeffDef_4 p K dep n f (k * t) := by
  induction k with
  | zero => exact aux_mem_lem_1506 (by simp) _
  | succ k ih =>
    rw [pow_succ]
    have h := aux_mem_lem_1868 ih hG
    rwa [show ((k + 1 : ℕ) : ℝ) * t = k * t + t by push_cast; ring]

theorem sum_prod_mem_of_finset_lem_19 {σ : Type} (s : Finset σ) (g : σ → AuxStruct4 (AuxStruct4 K dep) dep) (t : σ → ℝ)
    (h : ∀ i ∈ s, g i ∈ coeffDef_4 p K dep n f (t i)) :
    ∏ i ∈ s, g i ∈ coeffDef_4 p K dep n f (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact aux_mem_lem_1506 (by simp) _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact aux_mem_lem_1868 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end wittIdealPrimeDef

section linear
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {α β : WittVector p (aux_sym_1256.aux_sym_7932 p)}

variable (p n α β) in
def auxDef_10656 : aux_sym_6310.aux_sym_6440 (AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (auxDef_9200 n)) where
  F x := coeffDef_4 p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittAlgHomPrimeDef_5 p n α β) (-(x : ℝ) * p / (p : ℝ) ^ n)
  one := aux_mem_lem_1506 (by simp) _
  mul := by
    intro x y a b ha hb
    have h := aux_mem_lem_1868 ha hb
    have e : -((x + y : ℤ) : ℝ) * p / (p : ℝ) ^ n = -(x : ℝ) * p / (p : ℝ) ^ n + -(y : ℝ) * p /
        (p : ℝ) ^ n := by
      push_cast
      ring
    change a * b ∈ coeffDef_4 p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittAlgHomPrimeDef_5 p n α β)
        (-((x + y : ℤ) : ℝ) * p / (p : ℝ) ^ n)
    rw [e]
    exact h

theorem aux_lem_8075 (j : ℕ) : (auxDef_10656 p n α β).F (-1 * (p : ℤ) ^ j) =
    coeffDef_4 p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittAlgHomPrimeDef_5 p n α β) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  change coeffDef_4 p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittAlgHomPrimeDef_5 p n α β)
      (-((-1 * (p : ℤ) ^ j : ℤ) : ℝ) * p / (p : ℝ) ^ n) = _
  congr 1
  push_cast
  ring

theorem of_witt_lem_24 (m : ℕ) (a : WittVector p (AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (auxDef_9200 n))) :
    aux_sym_6310.aux_sym_3264 (auxDef_10656 p n α β) 0 m a :=
  fun _ _ => aux_mem_lem_1506 (by simp) _

theorem aux_lem_18892 (m : ℕ) (l : Fin 2) :
    aux_sym_6310.aux_sym_3264 (auxDef_10656 p n α β) (-1) m (aux_sym_3790 p (auxDef_9200 n) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) l) := by
  intro j _
  rw [aux_lem_8075]
  by_cases hj : j < n
  · have hc : (aux_sym_3790 p (auxDef_9200 n) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) l).coeff j =
        (X (⟨(l, j), hj⟩ : aux_sym_384 (auxDef_9200 n)) : AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (auxDef_9200 n)) := by
      simp [aux_sym_3790, auxDef_9200, hj]
    rw [hc, coeff_iff_lem_9]
    intro J
    erw [coeff_X']
    split_ifs with aux_sym_5952
    · subst aux_sym_5952
      exact aux_mem_lem_2339 (sub_nonpos.2
        (finsupp_eq_lem_179 (p := p) (dep := auxDef_9200 n) (⟨(l, j), hj⟩ : aux_sym_384 (auxDef_9200 n))).ge)
    · exact zero_mem _
  · have hc : (aux_sym_3790 p (auxDef_9200 n) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) l).coeff j = 0 := by
      simp [aux_sym_3790, auxDef_9200, hj]
    rw [hc]
    exact zero_mem _

theorem witt_ring_hom_lem_3 {m : ℕ} (hm : m < n) :
    aux_sym_6310.aux_sym_3264 (auxDef_10656 p n α β) (-1) m
      (WittVector.map (C : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) →+* AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (auxDef_9200 n))
        (wittAlgHomPrimeDef_5 p n α β)) := by
  intro j hj
  rw [aux_lem_8075, WittVector.map_coeff, coeff_iff_lem_9]
  intro J
  rw [coeff_C]
  split_ifs with aux_sym_5952
  · subst aux_sym_5952
    rw [show aux_sym_377 p 1 (0 : aux_sym_87 (auxDef_9200 n)) = 0 by simp [aux_sym_377], sub_zero]
    exact coeff_mem_lem_25 (hj.trans_lt hm)
  · exact zero_mem _

theorem coeff_mem_lem_53 {j : ℕ} (hj : j < n) :
    aux_sym_1175 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) ((wittAlgHomPrimeDef_5 p n α β).coeff j) ∈
      coeffDef_4 p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittAlgHomPrimeDef_5 p n α β) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hα : ∀ γ : WittVector p (aux_sym_1256.aux_sym_7932 p),
      WittVector.map (aux_sym_1175 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) :
        AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) →+* AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (auxDef_9200 n))
        (WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n))) γ) =
      WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (auxDef_9200 n)))
          γ := by
    intro γ
    ext i
    simp [WittVector.map_coeff]
  have hα' : ∀ γ : WittVector p (aux_sym_1256.aux_sym_7932 p),
      WittVector.map (C : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) →+* AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (auxDef_9200 n))
        (WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n))) γ) =
      WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (auxDef_9200 n)))
          γ := by
    intro γ
    ext i
    simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
  have ht : ∀ l : Fin 2, WittVector.truncate n
      (WittVector.map (aux_sym_1175 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) :
        AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) →+* AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (auxDef_9200 n))
        (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) l)) =
      WittVector.truncate n
        (WittVector.map
            (C : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) →+* AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (auxDef_9200 n))
          (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) l) + aux_sym_3790 p (auxDef_9200 n) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) l) :=
    fun l => witt_lem_63 (K := aux_sym_1256.aux_sym_7932 p) (dep := auxDef_9200 n)
      (aux_sym_3628.map (C : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) →+* AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (auxDef_9200 n))
        (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p)) + aux_sym_3790 p (auxDef_9200 n) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n))) l
  have key : WittVector.truncate n
      (WittVector.map (aux_sym_1175 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) :
        AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) →+* AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (auxDef_9200 n)) (wittAlgHomPrimeDef_5 p n α β)) =
      WittVector.truncate n
        (WittVector.map
            (C : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) →+* AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (auxDef_9200 n))
          (wittAlgHomPrimeDef_5 p n α β) +
        (WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (auxDef_9200 n))) α *
            aux_sym_3790 p (auxDef_9200 n) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) 0 +
          WittVector.map
              (algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (auxDef_9200 n))) β *
            aux_sym_3790 p (auxDef_9200 n) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) 1)) := by
    simp only [wittAlgHomPrimeDef_5, map_add, map_mul, hα, hα', ht]
    ring
  have hc : aux_sym_1175 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) ((wittAlgHomPrimeDef_5 p n α β).coeff j) =
      (WittVector.map (C : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) →+* AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (auxDef_9200 n))
          (wittAlgHomPrimeDef_5 p n α β) +
        (WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (auxDef_9200 n))) α *
            aux_sym_3790 p (auxDef_9200 n) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) 0 +
          WittVector.map
              (algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (auxDef_9200 n))) β *
            aux_sym_3790 p (auxDef_9200 n) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) 1)).coeff j := by
    have h := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) key
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff] at h
    exact h
  have hI : aux_sym_6310.aux_sym_3264 (auxDef_10656 p n α β) (-1) j
      (WittVector.map (C : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) →+* AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (auxDef_9200 n))
          (wittAlgHomPrimeDef_5 p n α β) +
        (WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (auxDef_9200 n))) α *
            aux_sym_3790 p (auxDef_9200 n) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) 0 +
          WittVector.map
              (algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (auxDef_9200 n))) β *
            aux_sym_3790 p (auxDef_9200 n) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) 1)) :=
    (witt_ring_hom_lem_3 hj).add ((((of_witt_lem_24 j _).mul (aux_lem_18892 j 0)).add
      ((of_witt_lem_24 j _).mul (aux_lem_18892 j 1))).aux_lem_439 (by norm_num))
  have h := hI j le_rfl
  rw [aux_lem_8075] at h
  rw [hc]
  exact h

theorem aux_mem_lem_2398 {ν : ℝ} {A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : Unit => n)}
    (hA : A ∈ submoduleDef_52 p (fun _ : Unit => n) (aux_sym_1256.aux_sym_7932 p) 1 ν) :
    aux_sym_1175 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p)
            (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Unit => n) (fun _ => wittAlgHomPrimeDef_5 p n α β) A) ∈
      coeffDef_4 p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittAlgHomPrimeDef_5 p n α β) ν := by
  rw [aux_iff_lem_1923] at hA
  have h_step_16576 : ∀ a ∈ A.support, aux_sym_1175 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p)
      (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Unit => n) (fun _ => wittAlgHomPrimeDef_5 p n α β) (monomial a (A.coeff a))) ∈
        coeffDef_4 p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittAlgHomPrimeDef_5 p n α β) ν := by
    intro a ha
    have aux_sym_8200 := sum_prod_mem_of_finset_lem_19 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (dep := auxDef_9200 n) (n := n)
      (f := wittAlgHomPrimeDef_5 p n α β) a.support
      (fun v => aux_sym_1175 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) ((wittAlgHomPrimeDef_5 p n α β).coeff v.1.2) ^ a v)
      (fun v => (a v : ℝ) * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n))
      (fun v _ => aux_mem_lem_2326 (coeff_mem_lem_53 v.2) _)
    have aux_sym_8921 : aux_sym_377 p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n) := by
      simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, aux_sym_3308]
    have heq : aux_sym_1175 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p)
        (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Unit => n) (fun _ => wittAlgHomPrimeDef_5 p n α β) (monomial a (A.coeff a))) =
        algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (auxDef_9200 n)) (A.coeff a) *
          ∏ v ∈ a.support, aux_sym_1175 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) ((wittAlgHomPrimeDef_5 p n α β).coeff v.1.2) ^ a v := by
      simp only [ev, aeval_monomial, map_mul, Finsupp.prod, map_prod, map_pow, AlgHom.commutes]
    rw [heq]
    refine aux_le_lem_6742 ?_ (aux_mem_lem_1868 (aux_mem_lem_1506 (t := 0) le_rfl _) aux_sym_8200)
    rw [zero_add, ← aux_sym_8921]
    exact hA a ha
  rw [A.as_sum, map_sum, map_sum]
  exact AddSubgroup.sum_mem _ h_step_16576
end linear

theorem aux_lem_10246 : wittPrimeDef_2 := by
  intro p _ n α β Q ν c I hQ hI
  have hcop : aux_sym_1175 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) Q ∈
      coeffDef_4 p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittAlgHomPrimeDef_5 p n α β) ν := by
    unfold wittIdealPrimeDef at hQ
    refine Submodule.span_induction
      (p := fun x _ => aux_sym_1175 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) x ∈
        coeffDef_4 p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittAlgHomPrimeDef_5 p n α β) ν) ?_ ?_ ?_ ?_ hQ
    · intro x hx
      obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
      exact aux_mem_lem_2398 hA
    · simp only [map_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      simp only [map_add]
      exact add_mem hx hy
    · intro r x _ hx
      simp only [smul_eq_mul, map_mul]
      have h := aux_mem_lem_1868
          (aux_mem_lem_1506 (t := 0) le_rfl (aux_sym_1175 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) r)) hx
      rwa [zero_add] at h
  rw [aux_eq_lem_4613]
  exact aux_le_lem_5385 (by linarith) (coeff_iff_lem_9.1 hcop I)

end aux_sym_4781.AuxNs6450

end
