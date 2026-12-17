module
public import Proofs.WittVector.WittNumberFieldPlaceDefs2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_286
open MvPolynomial aux_sym_5167.V
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open aux_sym_5167.aux_sym_10678.AuxNs5246 (AuxNs6115)

namespace AuxNs3636

variable {γ Φ B : Type} {s : ℕ} {Λ : Type} [CommRing Λ] (c : γ → Λ)

def aux_sym_7549 {ι : Type} : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι Λ :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (c g)) X)

theorem eval_eq_of_mvpoly_ring_hom_lem_18 {ι A : Type} [CommRing A] (f : Λ →+* A) (x : ι → A) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    aux_sym_636 (f ∘ c) x φ = eval₂ f x (aux_sym_7549 c φ) := by
  have h : aux_sym_636 (f ∘ c) x = (eval₂Hom f x).comp (aux_sym_7549 c) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int ((aux_sym_636 (f ∘ c) x).comp C)
        (((eval₂Hom f x).comp (aux_sym_7549 c)).comp C)) r
    · rintro (g | i) <;> simp [aux_sym_636, aux_sym_7549]
  exact RingHom.congr_fun h φ

theorem mvpoly_eq_lem_7 {ι : Type} (o : ι) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    aux_sym_7549 c (pderiv (Sum.inr o) φ) = pderiv o (aux_sym_7549 c φ) := by
  classical
  induction φ using MvPolynomial.induction_on with
  | C a => simp [aux_sym_7549, pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    have hX : aux_sym_7549 c (pderiv (Sum.inr o) (X n)) = pderiv o (aux_sym_7549 c (X n)) := by
      rcases n with g | j
      · simp [aux_sym_7549, pderiv_X, Pi.single_apply]
      · by_cases h : j = o
        · subst h; simp [aux_sym_7549, pderiv_X]
        · simp [aux_sym_7549, pderiv_X, Pi.single_apply, h]
    simp only [pderiv_mul, map_add, map_mul, hp, hX]

theorem mvpoly_le_lem_138 {ι : Type} (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    (aux_sym_7549 c φ).totalDegree ≤ φ.totalDegree := by
  classical
  conv_lhs => rw [φ.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine le_trans ?_ (le_totalDegree hd)
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  refine (totalDegree_mul _ _).trans ?_
  have hC : (aux_sym_7549 c (C (φ.coeff d) : MvPolynomial (γ ⊕ ι) ℤ)).totalDegree = 0 := by
    rw [aux_sym_7549, coe_eval₂Hom, eval₂_C, eq_intCast, ← map_intCast (C : Λ →+* MvPolynomial ι Λ), totalDegree_C]
  rw [hC, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_pow]
  refine (totalDegree_pow _ _).trans ?_
  have hX : (aux_sym_7549 c (X i : MvPolynomial (γ ⊕ ι) ℤ)).totalDegree ≤ 1 := by
    rcases i with g | j
    · simp [aux_sym_7549]
    · simpa [aux_sym_7549, X] using totalDegree_monomial_le (Finsupp.single j 1) (1 : Λ)
  calc d i * _ ≤ d i * 1 := Nat.mul_le_mul_left _ hX
    _ = d i := mul_one _

theorem of_mvpoly_ideal_lem_41 {A : Type} [CommRing A] (k : Λ →+* A) {I : Ideal (MvPolynomial γ ℤ)}
    (hc : AuxNs1139 I c) : AuxNs1139 I (k ∘ c) := by
  intro g hg
  have h : aeval (k ∘ c) g = k (aeval c g) := by
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _
  rw [h, hc g hg, map_zero]

variable (𝓜 : AuxNs400 γ s Φ B)

def den : MvPolynomial (Fin s) Λ := aux_sym_7549 c 𝓜.dl

abbrev Loc : Type := Localization.Away (den c 𝓜)

def mvpolyRingHomAlgHomDef : MvPolynomial (γ ⊕ Fin s) ℤ →+* Loc c 𝓜 := (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜)).comp (aux_sym_7549 c)

def aux_decl_124 : Polynomial (Loc c 𝓜) := 𝓜.W.map (mvpolyRingHomAlgHomDef c 𝓜)

abbrev AuxStruct9 : Type := AdjoinRoot (aux_decl_124 c 𝓜)

def aux_decl_158 : MvPolynomial (γ ⊕ Fin s) ℤ →+* AuxStruct9 c 𝓜 := (AdjoinRoot.of _).comp (mvpolyRingHomAlgHomDef c 𝓜)

def auxDef_1924 (i : Fin s) : AuxStruct9 c 𝓜 := AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (X i))

def aux_sym_153 : AuxStruct9 c 𝓜 := AdjoinRoot.root _

theorem aux_lem_6406 : IsUnit (aux_decl_158 c 𝓜 𝓜.dl) :=
  (IsLocalization.Away.algebraMap_isUnit (den c 𝓜)).map (AdjoinRoot.of _)

def auxDef_11183 : AuxStruct9 c 𝓜 := ↑(aux_lem_6406 c 𝓜).unit⁻¹

def gen (f : Φ) : AuxStruct9 c 𝓜 := auxDef_11183 c 𝓜 * (𝓜.el f).eval₂ (aux_decl_158 c 𝓜) (aux_sym_153 c 𝓜)

theorem alg_hom_eq_lem_330 (a : Λ) :
    algebraMap Λ (AuxStruct9 c 𝓜) a = AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (C a)) := by
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
    IsScalarTower.algebraMap_apply Λ (MvPolynomial (Fin s) Λ) (Loc c 𝓜), MvPolynomial.algebraMap_eq]

theorem alg_hom_eq_lem_21 : aux_sym_636 (algebraMap Λ (AuxStruct9 c 𝓜) ∘ c) (auxDef_1924 c 𝓜) = aux_decl_158 c 𝓜 := by
  apply MvPolynomial.ringHom_ext
  · intro r
    exact RingHom.congr_fun (RingHom.ext_int ((aux_sym_636 (algebraMap Λ (AuxStruct9 c 𝓜) ∘ c) (auxDef_1924 c 𝓜)).comp C)
      ((aux_decl_158 c 𝓜).comp C)) r
  · rintro (g | i)
    · simp [aux_sym_636, aux_decl_158, mvpolyRingHomAlgHomDef, aux_sym_7549, alg_hom_eq_lem_330]
    · simp [aux_sym_636, aux_decl_158, mvpolyRingHomAlgHomDef, aux_sym_7549, auxDef_1924]

theorem alg_hom_aeval_eq_of_mvpoly_lem_17 {ι A : Type} [CommRing A] [Algebra Λ A] (x : ι → A) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (aux_sym_7549 c φ) = aux_sym_636 (algebraMap Λ A ∘ c) x φ := by
  rw [aeval_def, eval_eq_of_mvpoly_ring_hom_lem_18]

theorem aeval_eq_of_mvpoly_lem_138 (φ : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aeval (auxDef_1924 c 𝓜) (aux_sym_7549 c φ) = aux_decl_158 c 𝓜 φ := by
  rw [alg_hom_aeval_eq_of_mvpoly_lem_17, alg_hom_eq_lem_21]

theorem eval_eq_zero_lem_8 : 𝓜.W.eval₂ (aux_decl_158 c 𝓜) (aux_sym_153 c 𝓜) = 0 := by
  rw [aux_decl_158, ← Polynomial.eval₂_map]
  exact AdjoinRoot.eval₂_root _

theorem eval_eq_lem_66 (f : Φ) :
    aux_decl_158 c 𝓜 𝓜.dl * gen c 𝓜 f = (𝓜.el f).eval₂ (aux_decl_158 c 𝓜) (aux_sym_153 c 𝓜) := by
  rw [gen, auxDef_11183, ← mul_assoc, IsUnit.mul_val_inv, one_mul]

theorem aux_sym_8590 {I : Ideal (MvPolynomial γ ℤ)} (h_step_36310 : mvpolyPolyIdealDef_4 𝓜 I) (hc : AuxNs1139 I c) :
    IsUnit (mvpolyPolyEvalDef_14 (algebraMap Λ (AuxStruct9 c 𝓜) ∘ c) (auxDef_1924 c 𝓜) (aux_sym_153 c 𝓜) (Polynomial.derivative 𝓜.W)) ∧
    (∀ f, gen c 𝓜 f * gen c 𝓜 (𝓜.inv f) = 1) ∧ (∀ i, gen c 𝓜 (𝓜.fr 𝓜.root i) = auxDef_1924 c 𝓜 i) ∧
    gen c 𝓜 (𝓜.aux_sym_4184 𝓜.root) = ∏ i, auxDef_1924 c 𝓜 i ∧
    ∀ β ≠ 𝓜.root, aux_sym_636 (algebraMap Λ (AuxStruct9 c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β) (𝓜.P β) = 0 ∧
      gen c 𝓜 (𝓜.u β) *
        aux_sym_636 (algebraMap Λ (AuxStruct9 c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      gen c 𝓜 (𝓜.u' β) * aux_sym_636 (algebraMap Λ (AuxStruct9 c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β)
        (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      gen c 𝓜 (𝓜.aux_sym_4184 β) * gen c 𝓜 (𝓜.fr (𝓜.par β) (𝓜.pos β)) * gen c 𝓜 (𝓜.u' β) =
        -(gen c 𝓜 (𝓜.aux_sym_4184 (𝓜.par β)) * gen c 𝓜 (𝓜.fr β (𝓜.pos β)) * gen c 𝓜 (𝓜.u β)) :=
  h_step_36310 (AuxStruct9 c 𝓜) (algebraMap Λ (AuxStruct9 c 𝓜) ∘ c) (auxDef_1924 c 𝓜) (aux_sym_153 c 𝓜) (gen c 𝓜)
    (of_mvpoly_ideal_lem_41 c _ hc) (by rw [alg_hom_eq_lem_21]; exact aux_lem_6406 c 𝓜)
    (by rw [mvpolyPolyEvalDef_14, alg_hom_eq_lem_21]; exact eval_eq_zero_lem_8 c 𝓜)
    (fun f => by rw [mvpolyPolyEvalDef_14, alg_hom_eq_lem_21]; exact eval_eq_lem_66 c 𝓜 f)

def aux_decl_320 (f : Φ) (a : ℕ) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  (𝓜.el f * Polynomial.X ^ a) %ₘ 𝓜.W

def auxDef_79 [Fintype Φ] [Fintype B] : ℕ :=
  (∑ β, (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
    (∑ f, ∑ a : Fin (𝓜.W.natDegree + 1), ∑ b : Fin (𝓜.W.natDegree + 1),
      ((aux_decl_320 𝓜 f a).coeff b).totalDegree) + 1

theorem sum_le_lem_309 {ι : Type} [Fintype ι] (h : ι → ℕ) (i : ι) : h i ≤ ∑ j, h j :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem aux_eq_lem_355 (f : Φ) (a : ℕ) :
    aux_decl_158 c 𝓜 𝓜.dl * gen c 𝓜 f * aux_sym_153 c 𝓜 ^ a = ∑ b : Fin (𝓜.W.natDegree + 1),
      aux_decl_158 c 𝓜 ((aux_decl_320 𝓜 f a).coeff b) * aux_sym_153 c 𝓜 ^ (b : ℕ) := by
  have hm := 𝓜.monic.1
  have key : (𝓜.el f * Polynomial.X ^ a).eval₂ (aux_decl_158 c 𝓜) (aux_sym_153 c 𝓜) =
      (aux_decl_320 𝓜 f a).eval₂ (aux_decl_158 c 𝓜) (aux_sym_153 c 𝓜) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div (𝓜.el f * Polynomial.X ^ a) 𝓜.W]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, eval_eq_zero_lem_8, zero_mul, add_zero]
    rfl
  have h1 : (𝓜.el f).eval₂ (aux_decl_158 c 𝓜) (aux_sym_153 c 𝓜) * aux_sym_153 c 𝓜 ^ a =
      (𝓜.el f * Polynomial.X ^ a).eval₂ (aux_decl_158 c 𝓜) (aux_sym_153 c 𝓜) := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  have aux_sym_8921 : (aux_decl_320 𝓜 f a).natDegree < 𝓜.W.natDegree + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ hm)
  rw [eval_eq_lem_66, h1, key, Polynomial.eval₂_eq_sum_range' (aux_decl_158 c 𝓜) aux_sym_8921, Finset.sum_range]

section Fintype
variable [Fintype Φ] [Fintype B] {I : Ideal (MvPolynomial γ ℤ)} (h_step_36310 : mvpolyPolyIdealDef_4 𝓜 I) (hc : AuxNs1139 I c)
include h_step_36310 hc

theorem aux_sym_1200 : gen c 𝓜 (𝓜.aux_sym_4184 𝓜.root) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr 𝓜.root i)) = 1 := by
  obtain ⟨-, hinv, aux_sym_5102, hph, -⟩ := aux_sym_8590 c 𝓜 h_step_36310 hc
  rw [hph, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← aux_sym_5102 i, hinv]

theorem aux_sym_3320 (β : B) (hβ : β ≠ 𝓜.root) :
    gen c 𝓜 (𝓜.aux_sym_4184 β) * (∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u' β) =
      -(gen c 𝓜 (𝓜.aux_sym_4184 (𝓜.par β)) * (∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) i))) * gen c 𝓜 (𝓜.u β)) := by
  obtain ⟨-, hinv, -, -, hst⟩ := aux_sym_8590 c 𝓜 h_step_36310 hc
  obtain ⟨-, -, -, h⟩ := hst β hβ
  have e1 := (Finset.mul_prod_erase Finset.univ (fun i => gen c 𝓜 (𝓜.inv (𝓜.fr β i)))
    (Finset.mem_univ (𝓜.pos β))).symm
  have e2 : ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) i)) = gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) *
      ∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (𝓜.pos β))]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [(𝓜.step β hβ).2 i (Finset.ne_of_mem_erase hi)]
  rw [e1, e2]
  linear_combination (gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) * gen c 𝓜 (𝓜.inv (𝓜.fr β (𝓜.pos β))) *
      ∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * h -
    (gen c 𝓜 (𝓜.aux_sym_4184 β) * gen c 𝓜 (𝓜.inv (𝓜.fr β (𝓜.pos β))) *
      (∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u' β)) *
      hinv (𝓜.fr (𝓜.par β) (𝓜.pos β)) -
    (gen c 𝓜 (𝓜.aux_sym_4184 (𝓜.par β)) * gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) *
      (∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u β)) *
      hinv (𝓜.fr β (𝓜.pos β))

theorem aeval_eq_of_mvpoly_lem_176 (φ : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (aux_sym_7549 c φ) = aux_decl_158 c 𝓜 φ := by
  have h : (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) = auxDef_1924 c 𝓜 := funext (aux_sym_8590 c 𝓜 h_step_36310 hc).2.2.1
  rw [h, aeval_eq_of_mvpoly_lem_138]

theorem rel (β : B) (hβ : β ≠ 𝓜.root) :
    aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (aux_sym_7549 c (𝓜.P β)) = 0 ∧
      gen c 𝓜 (𝓜.u β) * aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (pderiv none (aux_sym_7549 c (𝓜.P β))) = 1 ∧
      gen c 𝓜 (𝓜.u' β) * aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (pderiv (some (𝓜.pos β)) (aux_sym_7549 c (𝓜.P β))) = 1 := by
  have h_step_21392 : (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β))) =
      𝓜.arg (gen c 𝓜) β := by
    funext o; cases o <;> rfl
  obtain ⟨h0, h1, h2, -⟩ := (aux_sym_8590 c 𝓜 h_step_36310 hc).2.2.2.2 β hβ
  rw [h_step_21392, ← mvpoly_eq_lem_7, ← mvpoly_eq_lem_7, alg_hom_aeval_eq_of_mvpoly_lem_17, alg_hom_aeval_eq_of_mvpoly_lem_17, alg_hom_aeval_eq_of_mvpoly_lem_17]
  exact ⟨h0, h1, h2⟩

theorem aux_decl_225 (x : Φ) (a : Fin (𝓜.W.natDegree + 1)) :
    ∃ μ : Fin (𝓜.W.natDegree + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ auxDef_79 𝓜) ∧
      aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (den c 𝓜) * gen c 𝓜 x * aux_sym_153 c 𝓜 ^ (a : ℕ) =
        ∑ b, aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (μ b) * aux_sym_153 c 𝓜 ^ (b : ℕ) := by
  refine ⟨fun b => aux_sym_7549 c ((aux_decl_320 𝓜 x a).coeff b), fun b => ?_, ?_⟩
  · have h1 := mvpoly_le_lem_138 c ((aux_decl_320 𝓜 x a).coeff b)
    have h2 : ((aux_decl_320 𝓜 x a).coeff b).totalDegree ≤ ∑ f, ∑ a : Fin (𝓜.W.natDegree + 1),
        ∑ b : Fin (𝓜.W.natDegree + 1), ((aux_decl_320 𝓜 f a).coeff b).totalDegree :=
      (sum_le_lem_309 (fun b : Fin _ => ((aux_decl_320 𝓜 x a).coeff b).totalDegree) b).trans
        ((sum_le_lem_309 (fun a : Fin _ => ∑ b : Fin _, ((aux_decl_320 𝓜 x a).coeff b).totalDegree) a).trans
          (sum_le_lem_309 (fun f => ∑ a : Fin _, ∑ b : Fin _, ((aux_decl_320 𝓜 f a).coeff b).totalDegree) x))
    dsimp only
    unfold auxDef_79
    omega
  · simp only [den, aeval_eq_of_mvpoly_lem_176 c 𝓜 h_step_36310 hc]
    exact aux_eq_lem_355 c 𝓜 x a

def mvpolyPolyDef_19 : AuxNs6115 Λ (AuxStruct9 c 𝓜) s (auxDef_79 𝓜) 𝓜.W.natDegree Φ B where
  gen := gen c 𝓜
  fr := 𝓜.fr
  fr' β i := 𝓜.inv (𝓜.fr β i)
  inv β i := (aux_sym_8590 c 𝓜 h_step_36310 hc).2.1 _
  root := 𝓜.root
  par := 𝓜.par
  rk := 𝓜.rk
  pos := 𝓜.pos
  aux_sym_8621 := 𝓜.aux_sym_8621
  aux_sym_10494 := 𝓜.aux_sym_10494
  step := 𝓜.step
  P β := aux_sym_7549 c (𝓜.P β)
  u := 𝓜.u
  u' := 𝓜.u'
  deg β := by
    have h1 := mvpoly_le_lem_138 c (𝓜.P β)
    have h2 : (𝓜.P β).totalDegree ≤ ∑ β, (𝓜.P β).totalDegree := sum_le_lem_309 (fun β => (𝓜.P β).totalDegree) β
    unfold auxDef_79
    omega
  rel := rel c 𝓜 h_step_36310 hc
  jac β := gen c 𝓜 (𝓜.aux_sym_4184 β) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))
  aux_sym_1200 := aux_sym_1200 c 𝓜 h_step_36310 hc
  aux_sym_3320 := aux_sym_3320 c 𝓜 h_step_36310 hc
  δ := den c 𝓜
  ω a := aux_sym_153 c 𝓜 ^ (a : ℕ)
  fld_2087 := pow_zero _
  mvpoly_aeval_fld := by
    refine ⟨?_, ?_⟩
    · show IsUnit (aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (aux_sym_7549 c 𝓜.dl))
      rw [aeval_eq_of_mvpoly_lem_176 c 𝓜 h_step_36310 hc]
      exact aux_lem_6406 c 𝓜
    · have := mvpoly_le_lem_138 c 𝓜.dl
      show (aux_sym_7549 c 𝓜.dl).totalDegree ≤ auxDef_79 𝓜
      unfold auxDef_79
      omega
  table := aux_decl_225 c 𝓜 h_step_36310 hc

theorem aux_lem_85 : ringHomAlgHomDef_45 𝓜 c (mvpolyPolyDef_19 c 𝓜 h_step_36310 hc) := by
  obtain ⟨-, hinv, -⟩ := aux_sym_8590 c 𝓜 h_step_36310 hc
  refine ⟨rfl, rfl, fun β => ?_, ?_⟩
  · show (gen c 𝓜 (𝓜.aux_sym_4184 β) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * ∏ i, gen c 𝓜 (𝓜.fr β i) =
      gen c 𝓜 (𝓜.aux_sym_4184 β)
    rw [mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one (fun i _ => by rw [mul_comm]; exact hinv _), mul_one]
  · intro S _ τ T Θ v hu hW aux_sym_6589
    have h_step_30991 : ∀ φ, eval₂Hom τ T (aux_sym_7549 c φ) = aux_sym_636 (τ ∘ c) T φ := fun φ => (eval_eq_of_mvpoly_ring_hom_lem_18 c τ T φ).symm
    have hu0 : IsUnit (eval₂Hom τ T (den c 𝓜)) := by rw [den, h_step_30991]; exact hu
    obtain ⟨h_step_55205, aux_sym_9303, hL2⟩ : ∃ h_step_55205 : Loc c 𝓜 →+* S, h_step_55205.comp (mvpolyRingHomAlgHomDef c 𝓜) = aux_sym_636 (τ ∘ c) T ∧
        ∀ a, h_step_55205 (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (C a)) = τ a :=
      ⟨IsLocalization.Away.lift (den c 𝓜) hu0,
        RingHom.ext fun φ => by rw [RingHom.comp_apply, mvpolyRingHomAlgHomDef, RingHom.comp_apply, IsLocalization.Away.lift_eq, h_step_30991],
        fun a => by rw [IsLocalization.Away.lift_eq]; exact eval₂_C _ _ _⟩
    have hW' : (aux_decl_124 c 𝓜).eval₂ h_step_55205 Θ = 0 := by
      rw [aux_decl_124, Polynomial.eval₂_map, aux_sym_9303]
      exact hW
    obtain ⟨χ, h_step_31698, hθ, halg⟩ : ∃ χ : AuxStruct9 c 𝓜 →+* S, χ.comp (aux_decl_158 c 𝓜) = aux_sym_636 (τ ∘ c) T ∧
        χ (aux_sym_153 c 𝓜) = Θ ∧ ∀ a, χ (algebraMap Λ (AuxStruct9 c 𝓜) a) = τ a :=
      ⟨AdjoinRoot.lift h_step_55205 Θ hW',
        RingHom.ext fun φ => by rw [RingHom.comp_apply, aux_decl_158, RingHom.comp_apply, AdjoinRoot.lift_of, ← aux_sym_9303]; rfl,
        AdjoinRoot.lift_root hW',
        fun a => by rw [alg_hom_eq_lem_330, AdjoinRoot.lift_of, hL2]⟩
    refine ⟨χ, halg, fun f => ?_⟩
    have h1 : χ (aux_decl_158 c 𝓜 𝓜.dl) * χ (auxDef_11183 c 𝓜) = 1 := by
      rw [← map_mul, auxDef_11183, IsUnit.mul_val_inv, map_one]
    have h2 : χ ((𝓜.el f).eval₂ (aux_decl_158 c 𝓜) (aux_sym_153 c 𝓜)) = aux_sym_636 (τ ∘ c) T 𝓜.dl * v f := by
      rw [Polynomial.hom_eval₂, hθ, h_step_31698]
      exact (aux_sym_6589 f).symm
    have h3 : χ (aux_decl_158 c 𝓜 𝓜.dl) = aux_sym_636 (τ ∘ c) T 𝓜.dl := by rw [← h_step_31698]; rfl
    show χ (gen c 𝓜 f) = v f
    rw [gen, map_mul, h2, ← h3, ← mul_assoc, mul_comm (χ (auxDef_11183 c 𝓜)), h1, one_mul]

end Fintype
end AuxNs3636

theorem aux_lem_20920 : mvpolyIdealDef_9 := by
  intro γ Φ B _ _ s 𝓜
  refine ⟨AuxNs3636.auxDef_79 𝓜, 𝓜.W.natDegree, fun I h_step_36310 Λ _ c hc => ?_⟩
  exact ⟨AuxNs3636.AuxStruct9 c 𝓜, inferInstance, inferInstance, AuxNs3636.mvpolyPolyDef_19 c 𝓜 h_step_36310 hc,
    AuxNs3636.aux_lem_85 c 𝓜 h_step_36310 hc⟩

end aux_sym_5167.V.aux_sym_286
