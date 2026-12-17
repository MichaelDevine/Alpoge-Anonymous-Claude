module
public import Proofs.MvPolynomial.MvpolyPolyLocalizationEq4
public import Proofs.WittVector.WittMvpolyPoly48
public import Proofs.WittVector.WittGaloisNumberField

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs239.AuxNs1796
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs5246

section Evaluation
variable {γ ι : Type}

theorem eq_of_mvpoly_ring_hom_lem_2 {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : k (aux_sym_3563 c x P) = aux_sym_3563 c (k ∘ x) P := by
  simp only [aux_sym_3563, coe_eval₂Hom]
  rw [hom_eval₂, show k.comp (Int.castRingHom S) = Int.castRingHom S' from RingHom.ext_int _ _]
  congr 1
  funext v
  cases v <;> simp

theorem eq_of_mvpoly_poly_lem_47 {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : k (aux_sym_7206 c x Θ a) = aux_sym_7206 c (k ∘ x) (k Θ) a := by
  simp only [aux_sym_7206]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun P => eq_of_mvpoly_ring_hom_lem_2 k c x P

end Evaluation

theorem mvpoly_poly_lem_23 {σ : Type} {W : Polynomial (MvPolynomial σ ℤ)} (hW : W.Monic) {b : ℕ}
    (hb : ∀ k, (W.coeff k).totalDegree ≤ b) (n : ℕ) : ∀ (F : Polynomial (MvPolynomial σ ℤ)) (d : ℕ),
      (∀ k, n ≤ k → F.coeff k = 0) → (∀ k, (F.coeff k).totalDegree ≤ d) →
      ∀ k, ((F %ₘ W).coeff k).totalDegree ≤ d + n * b := by
  induction n with
  | zero =>
    intro F d hF _ k
    have zero : F = 0 := Polynomial.ext fun j => hF j (Nat.zero_le j)
    simp [zero]
  | succ n ih =>
    intro F d hF hd k
    by_cases hn : n < W.natDegree
    · rw [(Polynomial.modByMonic_eq_self_iff hW).2]
      · exact (hd k).trans (Nat.le_add_right _ _)
      · rw [Polynomial.degree_eq_natDegree hW.ne_zero]
        exact (Polynomial.degree_lt_iff_coeff_zero _ _).2 fun j hj => hF j (by omega)
    have coeff : ∀ j, (F - W * (Polynomial.C (F.coeff n) * Polynomial.X ^ (n - W.natDegree))).coeff j = F.coeff j -
        if n - W.natDegree ≤ j then W.coeff (j - (n - W.natDegree)) * F.coeff n else 0 := fun j => by
      rw [Polynomial.coeff_sub, ← mul_assoc, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C]
    have aux_sym_1626 : F %ₘ W = (F - W * (Polynomial.C (F.coeff n) * Polynomial.X ^ (n - W.natDegree))) %ₘ W := by
      rw [Polynomial.sub_modByMonic, Polynomial.self_mul_modByMonic hW, sub_zero]
    rw [aux_sym_1626]
    refine (ih _ (d + b) (fun j hj => ?_) (fun j => ?_) k).trans (le_of_eq (by ring))
    · rw [coeff, if_pos (by omega)]
      rcases hj.eq_or_lt with rfl | hj
      · rw [show n - (n - W.natDegree) = W.natDegree by omega, hW.coeff_natDegree, one_mul, sub_self]
      · rw [hF j hj, Polynomial.coeff_eq_zero_of_natDegree_lt (p := W) (by omega), zero_mul, sub_zero]
    · rw [coeff]
      refine (totalDegree_sub _ _).trans (max_le ((hd j).trans (Nat.le_add_right _ _)) ?_)
      split_ifs
      · exact (totalDegree_mul _ _).trans ((Nat.add_le_add (hb _) (hd n)).trans (add_comm b d).le)
      · simp

def auxDef_10994 (b : ℕ) : ℕ := 1 + b + b + (b + (2 * b + 1) * b)

variable {γ Φ B : Type} [Fintype Φ] [Fintype B] {s : ℕ}

theorem aux_le_lem_6584 {𝓜 : AuxNs400 γ s Φ B} {b : ℕ} (h : AuxNs4843 b 𝓜) :
    mvpolyPolyFinsetDef_10 𝓜 ≤ auxDef_10994 b := by
  obtain ⟨hdl, hW, h_step_16731, -, hP⟩ := h
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Finset.sup_le fun β _ => (hP β).1) 1) hdl.1)
    (Finset.sup_le fun t _ => mvpoly_poly_lem_23 𝓜.monic.1 (fun k => (hW.2 k).1) _ _ _
      (fun k hk => ?_) (fun k => ?_) _)
  · have ha := t.2.1.2
    have hd := (h_step_16731 t.1).1
    have hρ := hW.1
    rw [Polynomial.coeff_mul_X_pow', if_pos (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact ((h_step_16731 t.1).2 _).1
    · simp

theorem poly_ring_hom_eq_zero_lem (𝓜 : AuxNs400 γ s Φ B) {g : ℕ} (hg : mvpolyPolyFinsetDef_10 𝓜 ≤ g) (c : γ → ℤ) (hc : 𝓜.AuxNs1608 c) :
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (M : AuxNs6115 ℤ 𝒜 s g 𝓜.W.natDegree Φ B),
      (∀ β i, M.fr β i = 𝓜.fr β i) ∧ M.root = 𝓜.root ∧ (∀ β, M.aux_decl_26 β = M.gen (𝓜.aux_sym_4184 β)) ∧
      ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] (T : Fin s → TruncatedWittVector p n S)
        (Θ : TruncatedWittVector p n S), IsUnit (aux_sym_3563 c T 𝓜.dl) → aux_sym_7206 c T Θ 𝓜.W = 0 →
        ∃ χ : 𝒜 →+* TruncatedWittVector p n S, (∀ i, χ (M.gen (𝓜.fr 𝓜.root i)) = T i) ∧
          ∀ f, aux_sym_3563 c T 𝓜.dl * χ (M.gen f) = aux_sym_7206 c T Θ (𝓜.el f) := by
  classical
  obtain ⟨-, hinv, aux_sym_5102, h_step_34235, aux_sym_5024⟩ := hc (mvpolyLocalizationAlgHomDef 𝓜 c) (mvpolyLocalizationAlgHomDef_5 𝓜 c) (AdjoinRoot.root _) (aux_sym_6132 𝓜 c)
    (aux_lem_23359 𝓜 c) (aux_eq_zero_lem_841 𝓜 c) (aux_eq_lem_10931 𝓜 c)
  have hT : (fun i => aux_sym_6132 𝓜 c (𝓜.fr 𝓜.root i)) = mvpolyLocalizationAlgHomDef_5 𝓜 c := funext aux_sym_5102
  have h_step_7497 : ∀ β, 𝓜.arg (aux_sym_6132 𝓜 c) β =
      fun o : Option (Fin s) => aux_sym_6132 𝓜 c (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)) :=
    fun β => funext fun o => by cases o <;> rfl
  have aux_sym_7917 : Finset.univ.sup (fun β => (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
      Finset.univ.sup (fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
        (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree) < mvpolyPolyFinsetDef_10 𝓜 := by
    unfold mvpolyPolyFinsetDef_10; omega
  letI : Algebra ℤ (mvpolyLocalizationAlgHomDef 𝓜 c) := Ring.toIntAlgebra _
  refine ⟨mvpolyLocalizationAlgHomDef 𝓜 c, inferInstance,
    { gen := aux_sym_6132 𝓜 c
      fr := 𝓜.fr
      fr' := fun β i => 𝓜.inv (𝓜.fr β i)
      inv := fun β i => (hinv (𝓜.fr β i)).1
      root := 𝓜.root
      par := 𝓜.par
      rk := 𝓜.rk
      pos := 𝓜.pos
      aux_sym_8621 := 𝓜.aux_sym_8621
      aux_sym_10494 := 𝓜.aux_sym_10494
      step := 𝓜.step
      P := fun β => aux_sym_3563 c X (𝓜.P β)
      u := 𝓜.u
      u' := 𝓜.u'
      deg := fun β => lt_of_le_of_lt (mvpoly_le_lem_148 c _)
        (lt_of_le_of_lt (Finset.le_sup (f := fun β => (𝓜.P β).totalDegree) (Finset.mem_univ β)) (by omega))
      rel := fun β hβ => by
        obtain ⟨h1, h2, h3, -⟩ := aux_sym_5024 β hβ
        rw [h_step_7497] at h1 h2 h3
        refine ⟨?_, ?_, ?_⟩
        · rw [mvpoly_aeval_eq_lem_30]; exact h1
        · rw [mvpoly_eq_lem_29, mvpoly_aeval_eq_lem_30]; exact h2
        · rw [mvpoly_eq_lem_29, mvpoly_aeval_eq_lem_30]; exact h3
      jac := fun β => aux_sym_6132 𝓜 c (𝓜.aux_sym_4184 β) * ∏ i, aux_sym_6132 𝓜 c (𝓜.inv (𝓜.fr β i))
      aux_sym_1200 := by
        show aux_sym_6132 𝓜 c (𝓜.aux_sym_4184 𝓜.root) * ∏ i, aux_sym_6132 𝓜 c (𝓜.inv (𝓜.fr 𝓜.root i)) = 1
        rw [h_step_34235, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ => by rw [← aux_sym_5102 i]; exact (hinv _).1
      aux_sym_3320 := fun β hβ => by
        obtain ⟨-, -, -, hph⟩ := aux_sym_5024 β hβ
        have hE : ∏ i ∈ Finset.univ.erase (𝓜.pos β), aux_sym_6132 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i)) =
            ∏ i ∈ Finset.univ.erase (𝓜.pos β), aux_sym_6132 𝓜 c (𝓜.inv (𝓜.fr β i)) :=
          Finset.prod_congr rfl fun i hi => by rw [(𝓜.step β hβ).2 i (Finset.ne_of_mem_erase hi)]
        show aux_sym_6132 𝓜 c (𝓜.aux_sym_4184 β) * (∏ i, aux_sym_6132 𝓜 c (𝓜.inv (𝓜.fr β i))) * aux_sym_6132 𝓜 c (𝓜.u' β) =
          -(aux_sym_6132 𝓜 c (𝓜.aux_sym_4184 (𝓜.par β)) * (∏ i, aux_sym_6132 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i))) * aux_sym_6132 𝓜 c (𝓜.u β))
        rw [← Finset.mul_prod_erase Finset.univ (fun i => aux_sym_6132 𝓜 c (𝓜.inv (𝓜.fr β i))) (Finset.mem_univ (𝓜.pos β)),
          ← Finset.mul_prod_erase Finset.univ (fun i => aux_sym_6132 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i)))
            (Finset.mem_univ (𝓜.pos β)), hE]
        exact aux_eq_lem_12658 _ _ _ _ _ _ _ _ _ hph (hinv _).1 (hinv _).1
      δ := mvpolyDef_324 𝓜 c
      ω := fun a => AdjoinRoot.root _ ^ (a : ℕ)
      fld_2087 := by simp
      mvpoly_aeval_fld := ⟨by rw [hT, mvpoly_aeval_eq_lem_30]; exact aux_lem_23359 𝓜 c,
        (mvpoly_le_lem_148 c _).trans (by omega)⟩
      table := fun x a => ⟨fun b => aux_sym_3563 c X (((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W).coeff (b : ℕ)),
        fun b => (mvpoly_le_lem_148 c _).trans ((Finset.le_sup
          (f := fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
            (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree)
          (Finset.mem_univ (x, a, b))).trans (by omega)),
        by rw [hT]; simp only [mvpolyDef_324, mvpoly_aeval_eq_lem_30]; exact poly_coeff_lem_9 𝓜 c 𝓜.monic.1 x a⟩ },
    fun β i => rfl, rfl, fun β => ?_, fun p _ n S _ T Θ hdl h_step_30850 => ?_⟩
  · show (aux_sym_6132 𝓜 c (𝓜.aux_sym_4184 β) * ∏ i, aux_sym_6132 𝓜 c (𝓜.inv (𝓜.fr β i))) * ∏ i, aux_sym_6132 𝓜 c (𝓜.fr β i) =
      aux_sym_6132 𝓜 c (𝓜.aux_sym_4184 β)
    rw [mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ => by rw [mul_comm]; exact (hinv _).1, mul_one]
  · have e : (⇑(eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T) ∘ (X : Fin s → MvPolynomial (Fin s) ℤ)) = T :=
      funext fun i => by rw [Function.comp_apply, eval₂Hom_X']
    have hφ : ∀ P, eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T (aux_sym_3563 c X P) = aux_sym_3563 c T P := fun P =>
      (eq_of_mvpoly_ring_hom_lem_2 (eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T) c X P).trans (congrArg (fun y => aux_sym_3563 c y P) e)
    have hu : IsUnit (eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T (mvpolyDef_324 𝓜 c)) := by
      rw [mvpolyDef_324, hφ]; exact hdl
    obtain ⟨h_step_7997, hφ1⟩ : ∃ h_step_7997 : Localization.Away (mvpolyDef_324 𝓜 c) →+* TruncatedWittVector p n S,
        ∀ P, h_step_7997 (algebraMap _ _ P) = eval₂Hom (Int.castRingHom _) T P :=
      ⟨IsLocalization.Away.lift (S := Localization.Away (mvpolyDef_324 𝓜 c)) (mvpolyDef_324 𝓜 c) hu,
        fun P => IsLocalization.Away.lift_eq (mvpolyDef_324 𝓜 c) hu P⟩
    have h_step_54229 : (𝓜.W.map ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvpolyDef_324 𝓜 c))).comp
        (aux_sym_3563 c X))).eval₂ h_step_7997 Θ = 0 := by
      rw [Polynomial.eval₂_map,
        show h_step_7997.comp ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvpolyDef_324 𝓜 c))).comp (aux_sym_3563 c X)) =
          aux_sym_3563 c T from RingHom.ext fun P => by simp only [RingHom.comp_apply, hφ1, hφ]]
      exact h_step_30850
    obtain ⟨χ, hχ, h_step_40132⟩ : ∃ χ : mvpolyLocalizationAlgHomDef 𝓜 c →+* TruncatedWittVector p n S,
        (∀ a, χ (AdjoinRoot.of _ a) = h_step_7997 a) ∧ χ (AdjoinRoot.root _) = Θ :=
      ⟨AdjoinRoot.lift h_step_7997 Θ h_step_54229, fun a => AdjoinRoot.lift_of _, AdjoinRoot.lift_root _⟩
    have h_step_34301 : χ ∘ mvpolyLocalizationAlgHomDef_5 𝓜 c = T := funext fun i => by
      simp only [Function.comp_apply, mvpolyLocalizationAlgHomDef_5, hχ, hφ1, eval₂Hom_X']
    refine ⟨χ, fun i => ?_, fun f => ?_⟩
    · show χ (aux_sym_6132 𝓜 c (𝓜.fr 𝓜.root i)) = T i
      rw [aux_sym_5102 i]; exact congrFun h_step_34301 i
    · show aux_sym_3563 c T 𝓜.dl * χ (aux_sym_6132 𝓜 c f) = aux_sym_7206 c T Θ (𝓜.el f)
      rw [← h_step_34301, ← h_step_40132, ← eq_of_mvpoly_ring_hom_lem_2, ← eq_of_mvpoly_poly_lem_47, ← map_mul, aux_eq_lem_10931]

theorem option_ne_zero_of_poly_prime_lem (h_step_51169 : ∀ (p : ℕ) [Fact p.Prime], auxDef_12423 p (aux_sym_1256.aux_sym_7932 p)) (𝓜 : AuxNs400 γ s Φ B) (hs : 0 < s)
    {g c' : ℕ} (hg : mvpolyPolyFinsetDef_10 𝓜 ≤ g) (hc' : 1 ≤ c')
    (h_step_40890 : 100 * Fintype.card B * ((𝓜.W.natDegree + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ c') {l A : ℕ}
    (𝒜 : optionDef_135 γ Φ B s A)
    (hA : mvpolyPolyAlgHomDef_33 𝓜 l (4 * c') (2 ^ l * s * (l + 4 * c') + 4 * c') (27 * g * s ^ 2 * (4 * c')) 𝒜) (κ : γ → ℤ)
    (hκ : 𝓜.AuxNs1608 κ) (p : ℕ) [Fact p.Prime] (hp : 2 * 2 ^ l ≤ p) (h_step_35244 : A < p) :
    ∃ (Q₀ : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin s => 2 ^ l + 1)
      (R : AuxNs2085 B s A → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1),
      Q₀ ≠ 0 ∧ Q₀ ∈ submoduleDef_45 p _ _ 1 (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      ∀ f, R f ∈ submoduleDef_45 p _ _ 1 (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
        R f ∈ submoduleDef_45 p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
        𝒜.AuxNs781 κ p (2 ^ l + 1) f Q₀ (R f) := by
  obtain ⟨𝒜', _, M, hfr, aux_sym_5102, h_step_22666, hχ⟩ := poly_ring_hom_eq_zero_lem 𝓜 hg κ hκ
  have : DecidableEq B := Classical.decEq B
  obtain ⟨Q, h_step_17208, h_step_21559, h_step_37742⟩ := h_step_51169 p ℤ 𝒜' Φ B s g 𝓜.W.natDegree l c' M (Int.castRingHom _) hs hp
    h_step_40890
  have aux_sym_6094 : (0 : ℝ) < (p : ℝ) ^ 2 ^ l := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have key : ∀ f : AuxNs2085 B s A, ∃ R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1,
      R ∈ submoduleDef_45 p _ _ 1 (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      R ∈ submoduleDef_45 p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      𝒜.AuxNs781 κ p (2 ^ l + 1) f Q R := by
    intro f
    have hlocal : M.auxDef_8931 p (aux_sym_1256.aux_sym_7932 p) (Int.castRingHom _) l (2 ^ l)
        (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q f.1 f.aux_decl_961
        f.aux_decl_401 (f.sumDef_49 l (4 * c') (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) := by
      by_cases hk : f.2.1 = 0
      · have h_step_38735 : f.aux_decl_401 = 0 := by simp [AuxNs2085.aux_decl_401, hk]
        by_cases he : f.aux_decl_961 = 0
        · have hN : f.sumDef_49 l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') = 0 := by
            simp [AuxNs2085.sumDef_49, hk,      he]
          rw [h_step_38735, hN, zero_mul, he]
          exact (h_step_37742 f.1).1
        · have hN : f.sumDef_49 l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') =
              min (l + 4 * c' + ∑ i,        (f.aux_decl_961 i).natAbs) (2 ^ l * s * (l + 4 * c') + 4 * c') := by
            simp [AuxNs2085.sumDef_49, hk,      he]
          rw [h_step_38735, hN]
          refine (h_step_37742 f.1).2.1 f.aux_decl_961 ?_
          obtain ⟨i, hi⟩ := Function.ne_iff.1 he
          refine ⟨i, fun hdvd => hi (Int.eq_zero_of_abs_lt_dvd hdvd ?_)⟩
          have hb := (f.2.2 i).2
          have hA' : (A : ℤ) < p := by      exact_mod_cast h_step_35244
          rw [abs_lt]
          simp only [AuxNs2085.aux_decl_961]
          constructor <;> linarith [hb.1,   hb.2]
      · have h_step_38735 : f.aux_decl_401 = 1 := by simp [AuxNs2085.aux_decl_401, hk]
        have hN : f.sumDef_49 l (4 * c') (2   ^ l * s * (l + 4 * c') + 4 * c') = 2 ^ l * s * (l + 4 * c') + 4 * c' := by
          simp [AuxNs2085.sumDef_49, hk]
        rw [h_step_38735, hN]
        exact (h_step_37742 f.1).2.2 f.aux_decl_961
    obtain ⟨R, h1, h2, h3⟩ := option_mem_of_ring_hom_prime_lem 𝓜 𝒜 hA κ hκ p M hfr aux_sym_5102 h_step_22666 (hχ p (2 ^ l + 1)) Q f _ hlocal
    refine ⟨R, ?_, ?_, h3⟩
    · convert h1 using 2
      rw [eq_div_iff aux_sym_6094.ne']
      push_cast
      ring
    · convert h2 using 2
      rw [eq_div_iff aux_sym_6094.ne']
      push_cast
      ring
  choose R hR using key
  refine ⟨Q, R, h_step_17208, ?_, hR⟩
  refine aux_sym_6919.2 fun e he => (aux_sym_6919.1 h_step_21559 e he).trans (Nat.cast_le.2 ?_)
  have h1 : s * (l + 4 * c' + 1) ≤ 2 * (s * (l + 4 * c')) := by nlinarith
  have h2 : s * (l + 4 * c') ≤ 2 ^ l * s * (l + 4 * c') := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  linarith

end aux_sym_5167.aux_sym_10678.AuxNs239.AuxNs1796
