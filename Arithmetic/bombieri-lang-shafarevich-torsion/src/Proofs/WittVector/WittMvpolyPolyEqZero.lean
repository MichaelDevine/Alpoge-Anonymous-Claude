module
public import Proofs.WittVector.WittNumberFieldMvpoly14
public import Proofs.WittVector.WittMvpolyPoly27
public import Proofs.WittVector.WittMvpolyRingHom10
public import Proofs.WittVector.WittPolyPrimeIff

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_286 aux_sym_5167.V.AuxNs272
  aux_sym_5167.V.AuxNs272.AuxNs1642 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_5167.aux_sym_10678.Core (AuxNs400 AuxNs4661)
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)

private theorem witt_alg_hom_eq_zero_of_mvpoly_lem_2 (hfix : AuxNs229) (hlift : AuxNs4139)
    {γ Φ B : Type} [Fintype Φ] {s : ℕ} (𝓜 : AuxNs400 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (hH : mvpolyPolyIdealDef_4 𝓜 I) (hC : mvpolyPolyIdealDef_6 𝓜 I) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n t : ℕ) (c : γ → WittVector p K) (hn : 0 < n) (hc : AuxNs1139 I c) :
    ∃ ρ : aux_sym_3628 p Φ (AuxStruct4 (AuxNs536 K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
        ∀ J, ((ρ f).coeff j).coeff J ∈ submoduleDef_45 p _ K 1 (finsetDef_133 𝓜 * aux_sym_377 p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : aux_sym_3628 p (Fin s) A) (Θ : WittVector p A)
        (v : aux_sym_3628 p Φ A), aux_decl_954 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : aux_sym_87 fun _ : Fin s => n, t ≤ aux_sym_377 p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (aux_sym_2771 : WittVector p A) (v' : aux_sym_3628 p Φ A),
          aux_decl_954 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) aux_sym_2771 v' ∧
          ∀ f, AuxNs4661 n (v' f) (v f * (1 + WittVector.map
            (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f))) := by
  obtain ⟨fa, fa', fb, aux_sym_7073, hC⟩ := hC
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  set h_step_13421 := auxDef_1737 p (fun _ : Φ => m + 1) K (m + 1) Finset.univ
  have h_step_26462 : Monotone h_step_13421.F := aux_sym_6310.aux_mono_lem_153 _
  set v₀ : aux_sym_3628 p Φ (AuxNs536 K (m + 1) Φ) := aux_sym_3790 p (fun _ : Φ => m + 1) K
  set c₀ : γ → WittVector p (AuxNs536 K (m + 1) Φ) :=
    fun g => WittVector.map (algebraMap K (AuxNs536 K (m + 1) Φ)) (c g) with h_step_27915
  have hv₀ : ∀ f, v₀ f ∈ (wittDef_27 h_step_13421 m).F 1 := fun f =>
    (mem_of_finset_lem_39 (p := p) (dep := fun _ : Φ => m + 1) (K := K) (n := m + 1) Finset.univ f m).aux_lem_439
      (by simp)
  have hc₀ : ∀ g, c₀ g ∈ (wittDef_27 h_step_13421 m).F 1 := fun g =>
    aux_mono_lem_36 h_step_26462 m zero_le_one (aux_sym_6310.aux_sym_3264.aux_sym_2745 (S := AuxNs536 K (m + 1) Φ) (fun x => by
      rw [MvPolynomial.algebraMap_eq]; exact aux_sym_6310.aux_mem_lem_2219 _ x) (c g))
  have hT₀ : ∀ i, v₀ (𝓜.fr 𝓜.root i) ∈ (wittDef_27 h_step_13421 m).F 1 := fun i => hv₀ _
  have h_step_44881 : v₀ fa - v₀ fa' ∈ (wittDef_27 h_step_13421 m).F 1 := sub_mem (hv₀ fa) (hv₀ fa')
  have h_step_36023 : ∀ N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (AuxNs536 K (m + 1) Φ)),
      N ∈ (auxDef_10656 (wittDef_27 h_step_13421 m) (fun _ : Unit ⊕ Fin s => 0) 0).F (mvpolyPolyDef_8 𝓜) →
        ∀ a, aux_sym_6310.aux_sym_3264 h_step_13421 (mvpolyPolyDef_8 𝓜) m (N.coeff a) := fun N hN a => by
    have := (aux_sym_665 _ _ _ N).1 hN a
    rwa [zero_mul, add_zero] at this
  obtain ⟨η, hη⟩ := hfix p (AuxNs536 K (m + 1) Φ) Unit (Fin s) h_step_13421 m (mvpolyPolyDef_8 𝓜) t
    (fun _ => mvpolyPolyDef_7 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fa - v₀ fa') (v₀ aux_sym_7073)) h_step_26462
    (fun _ => h_step_36023 _ (aux_mem_lem_2393 𝓜 (wittDef_27 h_step_13421 m) (aux_mono_lem_36 h_step_26462 m) hc₀ hT₀ h_step_44881
      (hv₀ aux_sym_7073)))
    (fun _ a ha => aux_mem_lem_1975 𝓜 _ _ _ _ a ha)
  obtain ⟨η', aux_sym_600⟩ := hfix p (AuxNs536 K (m + 1) Φ) Unit (Fin s) h_step_13421 m (mvpolyPolyDef_8 𝓜) t
    (fun _ => mvpolyDef_221 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fb)) h_step_26462
    (fun _ => h_step_36023 _ (aux_mem_lem_1701 𝓜 (wittDef_27 h_step_13421 m) (aux_mono_lem_36 h_step_26462 m) hc₀ hT₀ (hv₀ fb)))
    (fun _ a ha => aux_mem_lem_1377 𝓜 _ _ _ a ha)
  set h_step_2014 := aux_sym_3790 p (fun _ : Fin s => m + 1) (AuxNs536 K (m + 1) Φ) with h_step_49734
  set aux_decl_699 : WittVector p (AuxNs536 K (m + 1) Φ) →+*
      WittVector p (AuxStruct4 (AuxNs536 K (m + 1) Φ) fun _ : Fin s => m + 1) :=
    WittVector.map C with h_step_20136
  set ρ : aux_sym_3628 p Φ (AuxStruct4 (AuxNs536 K (m + 1) Φ) fun _ : Fin s => m + 1) := fun f => aux_sym_7793 𝓜 (aux_decl_699 ∘ c₀)
    (fun i => aux_decl_699 (v₀ (𝓜.fr 𝓜.root i))) (aux_decl_699 (v₀ fa - v₀ fa')) (aux_decl_699 (v₀ fb)) (aux_decl_699 ∘ v₀) h_step_2014
    (η ()) (η' ()) f
    with h_step_16157
  refine ⟨ρ, ?_, ?_⟩
  · set Ψ := auxDef_10656 h_step_13421 (aux_sym_8158 p : aux_sym_384 (fun _ : Fin s => m + 1) → ℕ) (2 * (mvpolyPolyDef_8 𝓜 : ℤ))
    have hΨ : Monotone Ψ.F := aux_mono_lem_61 h_step_26462 _ _
    have hC' : ∀ {w γ'}, w ∈ (wittDef_27 h_step_13421 m).F γ' → aux_decl_699 w ∈ (wittDef_27 Ψ m).F γ' := fun hw j hj => by
      change (aux_decl_699 _).coeff j ∈ Ψ.F _
      rw [h_step_20136, WittVector.map_coeff]; exact aux_mem_lem_2498 _ _ (hw j hj)
    have h_step_31744 : ∀ i, h_step_2014 i ∈ (wittDef_27 Ψ m).F 0 := fun i j hj => by
      have h : (h_step_2014 i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by simp [h_step_49734, aux_sym_3790, hj]
      change (h_step_2014 i).coeff j ∈ Ψ.F _
      rw [h, zero_mul]
      exact aux_mem_lem_874 h_step_26462 _ (by positivity) _
    have h_step_51381 : ∀ ζ : aux_sym_3628 p Unit (AuxStruct4 (AuxNs536 K (m + 1) Φ) fun _ : Fin s => m + 1), (∀ j ≤ m, ∀ J,
        ((ζ ()).coeff j).coeff J ∈ h_step_13421.F (2 * (mvpolyPolyDef_8 𝓜 : ℤ) * ∑ k, (aux_sym_8248 p J k : ℤ))) →
          ζ () ∈ (wittDef_27 Ψ m).F 0 := fun ζ h j hj J => by
      have hs : (∑ k, (aux_sym_8248 p J k : ℤ)) = (Finsupp.weight (aux_sym_8158 p) J : ℤ) := by
        rw [← sum_eq_lem_609, Nat.cast_sum]
      have := h j hj J
      rw [hs] at this
      simpa using this
    have h_step_34280 : ∀ f, ρ f ∈ (wittDef_27 Ψ m).F (1 + (mvpolyPolyCoeffDef_14 (𝓜.el f) + 1)) := fun f =>
      aux_mem_lem_2264 𝓜 (wittDef_27 Ψ m) (aux_mono_lem_36 hΨ m) (fun g => hC' (hc₀ g)) (fun i => hC' (hT₀ i))
        (hC' h_step_44881)
        (hC' (hv₀ fb)) (fun f => hC' (hv₀ f)) h_step_31744 (h_step_51381 η fun j hj => (hη () j hj).2.1)
        (h_step_51381 η' fun j hj => (aux_sym_600 () j hj).2.1) f
    set G := auxDef_1622 p (AuxNs536 K (m + 1) Φ) (Fin s) (m + 1) with h_step_30488
    have htop : ∀ w, w ∈ (wittDef_27 (p := p) G m).F 0 := fun w j _ => by
      simpa using aux_mem_lem_682 (w.coeff j)
    set h_step_56002 := idealDef_7 (wittDef_27 G m) htop (-1)
    have h_step_31596 : ∀ i, h_step_2014 i ∈ h_step_56002 := fun i j hj => coeff_mem_lem_23 i hj
    have h_step_31762 : ∀ ζ : aux_sym_3628 p Unit (AuxStruct4 (AuxNs536 K (m + 1) Φ) fun _ : Fin s => m + 1), (∀ j ≤ m,
        (ζ ()).coeff j ∈ submoduleDef_52 p (fun _ : Fin s => m + 1) (AuxNs536 K (m + 1) Φ) 1 ((p : ℝ) ^ j / p ^ m)) →
          ζ () ∈ h_step_56002 := fun ζ h j hj => aux_mem_lem_1620 (h j hj)
    have h_step_46568 : ∀ f, ρ f ∈ h_step_56002 := fun f => mem_of_ideal_lem_14 𝓜 h_step_56002 _ _ _ _ _ h_step_31596
      (h_step_31762 η fun j hj => (hη () j hj).1) (h_step_31762 η' fun j hj => (aux_sym_600 () j hj).1) f
    intro f j hj
    have hj' : j ≤ m := Nat.le_of_lt_succ hj
    have hG : ∀ a ∈ ((ρ f).coeff j).support, p ^ j ≤ Finsupp.weight (aux_sym_8158 p) a := by
      have h1 := h_step_46568 f j hj'
      have h2 : (ρ f).coeff j ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 (AuxNs536 K (m + 1) Φ) fun v : aux_sym_384 (fun _ : Fin s => m + 1) =>
          -(aux_sym_8158 p v : ℤ)).F (-((p ^ j : ℕ) : ℤ)) := by simpa [h_step_30488, auxDef_1622] using h1
      exact (aux_sym_6310.iff_of_mvpoly_lem_40).1 h2
    have hpj : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
    refine ⟨?_, fun J => ?_⟩
    · by_contra h0
      have := hG 0 (mem_support_iff.2 h0)
      rw [map_zero] at this
      omega
    · by_cases aux_sym_5952 : J ∈ ((ρ f).coeff j).support
      swap
      · rw [notMem_support_iff.1 aux_sym_5952]; exact zero_mem _
      have hw : ((p ^ j : ℕ) : ℤ) ≤ (Finsupp.weight (aux_sym_8158 p) J : ℤ) := by
        exact_mod_cast hG J aux_sym_5952
      have h_step_4516 : (mvpolyPolyCoeffDef_14 (𝓜.el f) : ℤ) ≤
          (Finset.univ.sup fun f => mvpolyPolyCoeffDef_14 (𝓜.el f) : ℕ) := by
        exact_mod_cast Finset.le_sup (f := fun f => mvpolyPolyCoeffDef_14 (𝓜.el f)) (Finset.mem_univ f)
      have hmem : ((ρ f).coeff j).coeff J ∈
          h_step_13421.F ((finsetDef_133 𝓜 * Finsupp.weight (aux_sym_8158 p) J : ℕ) : ℤ) := by
        refine h_step_26462 ?_ (h_step_34280 f j hj' J)
        push_cast at hw ⊢
        simp only [finsetDef_133]
        push_cast
        have e1 := mul_le_mul_of_nonneg_left hw
          (by positivity : (0 : ℤ) ≤ (mvpolyPolyCoeffDef_14 (𝓜.el f) : ℤ) + 2)
        have e2 := mul_le_mul_of_nonneg_right (by linarith : (mvpolyPolyCoeffDef_14 (𝓜.el f) : ℤ) + 2 ≤
          ((Finset.univ.sup fun f => mvpolyPolyCoeffDef_14 (𝓜.el f) : ℕ) : ℤ) + 2)
          (by positivity : (0 : ℤ) ≤ (Finsupp.weight (aux_sym_8158 p) J : ℤ))
        nlinarith
      have h_step_28213 := (aux_sym_6310.iff_of_mvpoly_lem_13 (w := aux_sym_6278 p (m + 1) (Finset.univ : Finset Φ))).1 hmem
      rw [submoduleDef_45, mem_restrictSupport_iff]
      intro a ha
      have h1 := h_step_28213 a (Finset.mem_coe.1 ha)
      have h2 := finsupp_eq_of_finset_lem_6 (p := p) (dep := fun _ : Φ => m + 1) (n := m + 1) (fun _ => le_rfl)
        Finset.univ a
      have h3 := aux_eq_lem_10467 (p := p) J
      have hind : aux_sym_5845 (Finset.univ : Finset Φ) = 1 := funext fun l => by simp [aux_sym_5845]
      rw [hind] at h2
      change aux_sym_377 p 1 a ≤ (finsetDef_133 𝓜 : ℝ) * aux_sym_377 p 1 J
      have hpn : (0 : ℝ) < (p : ℝ) ^ (m + 1) := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
      have h4 : (Finsupp.weight (aux_sym_6278 p (m + 1) (Finset.univ : Finset Φ)) a : ℝ) ≤
          finsetDef_133 𝓜 * (Finsupp.weight (aux_sym_8158 p) J : ℝ) := by exact_mod_cast h1
      have h5 : aux_sym_377 p 1 a * (p : ℝ) ^ (m + 1) ≤
          ((finsetDef_133 𝓜 : ℝ) * aux_sym_377 p 1 J) * (p : ℝ) ^ (m + 1) := by
        rw [← h2, mul_assoc, h3]
        have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        nlinarith
      exact le_of_mul_le_mul_right h5 hpn
  · intro A _ _ T ε Θ v hP hε
    rcases subsingleton_or_nontrivial A with hA | hA
    · have : Subsingleton (WittVector p A) :=
        ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
      exact ⟨Θ, v,
        ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
        fun _ _ _ => Subsingleton.elim _ _⟩
    have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    set aux_sym_10311 : γ → WittVector p A := fun g => WittVector.map (algebraMap K A) (c g) with h_step_54585
    set aux_lem_9391 : AuxNs536 K (m + 1) Φ →+* A := (ev K (fun _ : Φ => m + 1) v).toRingHom with h_step_43194
    set E : (AuxStruct4 (AuxNs536 K (m + 1) Φ) fun _ : Fin s => m + 1) →+* A :=
      eval₂Hom aux_lem_9391 fun x => (ε x.1.1).coeff x.1.2 with hE
    set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
    have h_step_32556 : AuxNs1139 I aux_sym_10311 := fun q hq => by
      have h := congrArg (WittVector.map (algebraMap K A)) (hc q hq)
      rw [map_zero] at h
      rw [← h, aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom,
        RingHom.ext_int ((WittVector.map (algebraMap K A)).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
    obtain ⟨-, hinv, aux_sym_5102, -, -⟩ := hH (WittVector p A) aux_sym_10311 T Θ v h_step_32556 hP.1 hP.2.1 hP.2.2
    obtain ⟨h_step_11001, hb, he⟩ := hC (WittVector p A) aux_sym_10311 T Θ v h_step_32556 hP.1 hP.2.1 hP.2.2
    have s1 : ∀ w, WittVector.map E (aux_decl_699 w) = WittVector.map aux_lem_9391 w := fun w =>
      WittVector.ext fun j => by simp [hE, h_step_20136, WittVector.map_coeff]
    have s2 : ∀ g, WittVector.map aux_lem_9391 (c₀ g) = aux_sym_10311 g := fun g =>
      WittVector.ext fun j => by simp [h_step_27915, h_step_54585, h_step_43194, WittVector.map_coeff]
    have aux_sym_7098 : ∀ f, tr (WittVector.map aux_lem_9391 (v₀ f)) = tr (v f) := fun f =>
      witt_lem_63 (K := K) (dep := fun _ : Φ => m + 1) v f
    have aux_sym_9858 : ∀ i, tr (WittVector.map E (h_step_2014 i)) = tr (ε i) := fun i =>
      witt_coeff_eq_of_ring_hom_lem_2 aux_lem_9391 ε i
    have aux_sym_2697 : tr (v fa) - tr (v fa') = tr Θ := by rw [← map_sub, h_step_11001]
    have h_step_12634 : ∀ P ∈ submoduleDef_52 p (fun _ : Fin s => m + 1) (AuxNs536 K (m + 1) Φ) 1 t, E P = 0 :=
        fun P hP => by
      rw [P.as_sum, map_sum]
      refine Finset.sum_eq_zero fun J aux_sym_5952 => ?_
      have aux_sym_8921 : (t : ℝ) ≤ aux_sym_377 p 1 J := ((mem_restrictSupport_iff _).1 hP) (Finset.mem_coe.2 aux_sym_5952)
      have h0 := hε J aux_sym_8921
      simp only [ev, aeval_monomial, map_one, one_mul] at h0
      rw [hE, eval₂Hom_monomial, h0, mul_zero]
    have h_step_15580 : ∀ x : aux_sym_384 (fun _ : Fin s => m + 1), IsNilpotent ((ε x.1.1).coeff x.1.2) :=
      coeff_lem_43 (K := K) ε hε
    have h_step_40438 : ∀ P : AuxStruct4 (AuxNs536 K (m + 1) Φ) (fun _ : Fin s => m + 1), (∀ a ∈ P.support, a ≠ 0) →
        IsNilpotent (E P) := fun P hP => by
      have h_step_26873 : P ∈ Ideal.span (X '' Set.univ) := mem_ideal_span_X_image.2 fun a ha => by
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (hP a ha)
        exact ⟨i, Set.mem_univ _, by simpa using hi⟩
      have hle : Ideal.span (X '' Set.univ) ≤ (nilradical A).comap E :=
          Ideal.span_le.2 fun _ ⟨x, _, hx⟩ => by
        rw [← hx]
        change E (X x) ∈ nilradical A
        rw [hE, eval₂Hom_X']
        exact mem_nilradical.2 (h_step_15580 x)
      exact mem_nilradical.1 (hle h_step_26873)
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have h_step_24164 : IsNilpotent ((WittVector.map E (η ())).coeff 0) := by
      rw [WittVector.map_coeff]
      refine h_step_40438 _ fun a ha h0 => ?_
      have h := ((mem_restrictSupport_iff _).1 (hη () 0 (Nat.zero_le m)).1) (Finset.mem_coe.2 ha)
      subst h0
      have aux_sym_6653 : aux_sym_377 p 1 (0 : aux_sym_87 fun _ : Fin s => m + 1) = 0 := by simp [aux_sym_377]
      have : (0 : ℝ) < (p : ℝ) ^ 0 / p ^ m := div_pos (by simp) (pow_pos hp0 m)
      simp only [Set.mem_ofPred_eq, aux_sym_6653] at h
      linarith
    have h_step_15481 : ∀ (ζ : aux_sym_3628 p Unit (AuxStruct4 (AuxNs536 K (m + 1) Φ) fun _ : Fin s => m + 1))
        (N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (AuxNs536 K (m + 1) Φ))),
        (∀ j ≤ m, (ζ () - eval₂ aux_decl_699 (Sum.elim ζ h_step_2014) N).coeff j ∈ submoduleDef_52 p _ (AuxNs536 K (m + 1) Φ) 1 t) →
          tr (WittVector.map E (ζ ())) =
            eval₂Hom ((tr.comp (WittVector.map E)).comp aux_decl_699)
              (fun i => (tr.comp (WittVector.map E)) (Sum.elim ζ h_step_2014 i)) N :=
      fun ζ N h => by
        have h1 : tr (WittVector.map E (ζ () - eval₂ aux_decl_699 (Sum.elim ζ h_step_2014) N)) = tr 0 :=
          aux_sym_6310.witt_coeff_iff_lem_4.2 fun j hj => by
            rw [WittVector.map_coeff, WittVector.zero_coeff]; exact h_step_12634 _ (h j hj)
        rw [map_sub, map_sub, map_zero, sub_eq_zero] at h1
        rw [h1, ← comp_eval₂Hom]
        rfl
    have h_step_19991 : tr (WittVector.map E (η ())) = tr (-v aux_sym_7073 * (mvpolyPolyEvalDef_14 aux_sym_10311 (fun i => T i + ε i)
        (Θ + WittVector.map E (η ())) 𝓜.W - mvpolyPolyEvalDef_14 aux_sym_10311 T Θ 𝓜.W -
        mvpolyPolyEvalDef_14 aux_sym_10311 T Θ (Polynomial.derivative 𝓜.W) * WittVector.map E (η ()))) := by
      rw [h_step_15481 η _ fun j hj => (hη () j hj).2.2, poly_eval_of_ring_hom_lem]
      simp only [map_mul, map_neg, map_sub, map_add, eq_of_mvpoly_poly_lem_26, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, aux_sym_7098, aux_sym_9858, aux_sym_5102, aux_sym_2697]
    have h_step_32718 : tr (WittVector.map E (η' ())) = tr (-v fb * (aux_sym_636 aux_sym_10311 (fun i => T i + ε i) 𝓜.dl -
        aux_sym_636 aux_sym_10311 T 𝓜.dl) * (v fb + WittVector.map E (η' ()))) := by
      rw [h_step_15481 η' _ fun j hj => (aux_sym_600 () j hj).2.2, eval_of_ring_hom_lem]
      simp only [map_mul, map_neg, map_sub, map_add, of_mvpoly_lem_168, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, aux_sym_7098, aux_sym_9858, aux_sym_5102]
    have h_step_32397 : ∀ f, tr (WittVector.map E (ρ f)) = tr (aux_sym_7793 𝓜 aux_sym_10311 T Θ (v fb) v ε
        (WittVector.map E (η ())) (WittVector.map E (η' ())) f) := fun f => by
      simp only [h_step_16157, of_ring_hom_lem_140, Function.comp_def, s1, s2, aux_sym_7098, aux_sym_9858, aux_sym_5102, map_sub, aux_sym_2697]
    obtain ⟨aux_sym_2771, v', hP', h_step_12015⟩ := witt_exists_of_poly_coeff_lem 𝓜 hlift m fb aux_sym_7073 hP hinv hb he
      (fun i => h_step_15580 ⟨(i, 0), Nat.succ_pos m⟩) h_step_24164 h_step_19991 h_step_32718
    refine ⟨aux_sym_2771, v', hP', fun f => ?_⟩
    have h := h_step_12015 f
    rw [witt_iff_lem_2] at h ⊢
    rw [h, map_mul, map_mul, map_add, map_add, map_one, h_step_32397]

private theorem le_of_mvpoly_poly_lem_8 {σ : Type} {g : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (h : AuxNs4315 g a) : mvpolyPolyCoeffDef_14 a ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have h1 := (h.2 k).1
    have h2 := Polynomial.le_natDegree_of_mem_supp k hk
    have h3 := h.1
    omega

private theorem poly_le_of_mvpoly_lem_17 {σ : Type} {g : ℕ}
    {a : Polynomial (MvPolynomial σ ℤ)} (h : AuxNs4315 g a) :
    mvpolyPolyCoeffDef_14 (Polynomial.derivative a) ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have aux_sym_8036 : a.coeff (k + 1) ≠ 0 := fun h0 => by
      simp [Polynomial.mem_support_iff, Polynomial.coeff_derivative, h0] at hk
    have h1 : ((Polynomial.derivative a).coeff k).totalDegree ≤ g := by
      rw [Polynomial.coeff_derivative]
      refine (totalDegree_mul _ _).trans ?_
      have : ((k : MvPolynomial σ ℤ) + 1) = C ((k : ℤ) + 1) := by simp
      rw [this, totalDegree_C, add_zero]
      exact (h.2 (k + 1)).1
    have h2 := Polynomial.le_natDegree_of_ne_zero aux_sym_8036
    have h3 := h.1
    omega

private theorem aux_le_lem_7197 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s g : ℕ}
    {𝓜 : AuxNs400 γ s Φ B} (h : AuxNs4843 g 𝓜) : finsetDef_133 𝓜 ≤ 6 * g + 6 := by
  obtain ⟨-, hdl, hW, h_step_16731, -⟩ := h
  have he : Finset.univ.sup (fun f => mvpolyPolyCoeffDef_14 (𝓜.el f)) ≤ 2 * g :=
    Finset.sup_le fun f _ => le_of_mvpoly_poly_lem_8 (h_step_16731 f)
  have hf : mvpolyPolyDef_8 𝓜 ≤ 2 * g + 2 := by
    have := le_of_mvpoly_poly_lem_8 hW
    have := poly_le_of_mvpoly_lem_17 hW
    have := hdl.1
    simp only [mvpolyPolyDef_8]
    omega
  simp only [finsetDef_133]
  omega

private theorem aux_le_lem_739 {a : ℕ} {G G' : ℕ → ℕ} (hG : AuxNs57 a G G') (g : ℕ) :
    6 * g + 6 ≤ G' g := by
  obtain ⟨⟨hmono, h_step_19720⟩, aux_sym_6565⟩ := hG
  have h_step_32201 : ∀ b, (b + 2) ^ 3 ≤ G b := fun b => by
    refine le_trans ?_ (h_step_19720 b)
    have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
    calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
  have hle : ∀ b, b ≤ G b := fun b =>
    (le_trans (by omega) (Nat.le_self_pow (by norm_num) (b + 2))).trans (h_step_32201 b)
  have h_step_9810 : G^[1] g ≤ G^[9] g := hmono.monotone_iterate_of_le_map (hle g) (by norm_num)
  have aux_sym_8159 : 6 * g + 6 ≤ (g + 2) ^ 3 := by
    ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  calc 6 * g + 6 ≤ (g + 2) ^ 3 := aux_sym_8159
    _ ≤ G g := h_step_32201 g
    _ = G^[1] g := rfl
    _ ≤ G^[9] g := h_step_9810
    _ ≤ G' g := aux_sym_6565 g

theorem AuxNs4522.aux_lem_17111 : AuxNs3273 wittMvpolyIdealDef_2 := by
  intro a G G' hG γ Φ B _ _ _ s 𝓜 I g hH hC hB
  exact ⟨finsetDef_133 𝓜, (aux_le_lem_7197 hB).trans (aux_le_lem_739 hG g),
    witt_alg_hom_eq_zero_of_mvpoly_lem_2 aux_lem_354 AuxNs4139.aux_sym_4325 𝓜 I hH hC⟩

end aux_sym_5167.V.AuxNs391
