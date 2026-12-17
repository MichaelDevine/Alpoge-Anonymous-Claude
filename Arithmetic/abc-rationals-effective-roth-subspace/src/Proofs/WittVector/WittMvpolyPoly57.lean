import Proofs.WittVector.WittNumberFieldPlaceDefs4
import Proofs.WittVector.WittMvpolyPolyMem8

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 aux_sym_5167.V aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.aux_sym_7037
  aux_sym_9190.AuxNs896.AuxNs4816
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section Main

private theorem of_mvpoly_ideal_lem_34 {g g' : ℕ} (hg : g ≤ g') {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ}
    {𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit} {I : Ideal (MvPolynomial γ ℤ)} (h : AuxNs91 g 𝓜 I) : AuxNs91
        g' 𝓜 I := by
  unfold AuxNs91 AuxNs508.cardDef_18 AuxNs4315 aux_sym_388 at *
  obtain ⟨h1, h2, hb1, hb2, ⟨h_step_52102, h_step_34045⟩, h_step_53896, h_step_30172⟩ := h
  have hp : 2 ^ g ≤ 2 ^ g' := Nat.pow_le_pow_right two_pos hg
  exact ⟨h1, h2, hb1.trans hg, ⟨hb2.1.trans hg, hb2.2.trans hp⟩,
    ⟨h_step_52102.trans hg, fun k => ⟨(h_step_34045 k).1.trans hg, (h_step_34045 k).2.trans hp⟩⟩,
    fun f => ⟨(h_step_53896 f).1.trans hg, fun k => ⟨((h_step_53896 f).2 k).1.trans hg, ((h_step_53896 f).2 k).2.trans hp⟩⟩,
    fun β => ⟨(h_step_30172 β).1.trans hg, (h_step_30172 β).2.trans hp⟩⟩

private theorem aux_le_lem_7960 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (x : ℕ) :
    (x + 2) ^ 4 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  unfold aux_sym_6031
  have h4 : 4 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ a + 10) 2)
  calc (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h4

private theorem aux_le_lem_9621 {a : ℕ} {G G' : ℕ → ℕ} (aux_sym_5024 : AuxNs57 a G G') {g d E : ℕ}
    (aux_sym_4448 : d ≤ g) (hE : E ≤ G (2 * g)) :
    d * G (2 * g) ≤ G' g ∧ E * g + d * G (2 * g) + d * (E * g + g) ≤ G' g := by
  have hG := aux_sym_5024.1
  have h_step_28230 : ∀ x, x ≤ (x + 2) ^ 4 := fun x =>
    le_trans (Nat.le_add_right x 2) (Nat.le_self_pow (by norm_num) _)
  have hle : ∀ x, x ≤ G x := fun x => (h_step_28230 x).trans (aux_le_lem_7960 hG x)
  have h2g : 2 * g ≤ G g := by
    refine le_trans ?_ (aux_le_lem_7960 hG g)
    calc 2 * g ≤ (g + 2) * (g + 2) := by nlinarith
      _ = (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hby : G (2 * g) ≤ G (G g) := hG.1 h2g
  have hgy : g ≤ G (G g) := (hle g).trans (hle _)
  have hF : G (G (G g)) ≤ G' g := by
    have hmono : Monotone fun k => G^[k] g := monotone_nat_of_le_succ fun k => by
      simp only [Function.iterate_succ_apply']
      exact hle _
    have h3 : G^[3] g = G (G (G g)) := rfl
    rw [← h3]
    exact (hmono (by norm_num : 3 ≤ 9)).trans (aux_sym_5024.2 g)
  generalize G (G g) = y at hby hgy hF
  generalize G (2 * g) = b at hby hE ⊢
  have h_step_8918 : y * y + y * y + y * (y * y + y) ≤ (y + 2) ^ 4 := by
    have : (y + 2) ^ 4 = y * y * y * y + 8 * (y * y * y) + 24 * (y * y) + 32 * y + 16 := by ring
    rw [this]
    nlinarith [Nat.zero_le (y * y * y * y)]
  have h_step_17485 := aux_le_lem_7960 hG y
  have h1 : E * g ≤ y * y := Nat.mul_le_mul (hE.trans hby) hgy
  have h2 : d * b ≤ y * y := Nat.mul_le_mul (aux_sym_4448.trans hgy) hby
  have h3 : d * (E * g + g) ≤ y * (y * y + y) :=
    Nat.mul_le_mul (aux_sym_4448.trans hgy) (Nat.add_le_add h1 hgy)
  constructor <;> omega

theorem aux_lem_23785 : AuxNs4816 := by
  intro a G G' aux_sym_5024 hJC γ Φ _ _ s 𝓜 I n g hV hn hna p _ c hc P hP hgen
  classical
  have hV2 : AuxNs91 (2 * g) 𝓜 I := of_mvpoly_ideal_lem_34 (by omega) hV
  obtain ⟨hM, h_step_24148, hB⟩ := hV
  unfold AuxNs508.cardDef_18 AuxNs4315 aux_sym_388 at hB
  obtain ⟨E, hE, aux_sym_5952⟩ := hJC γ Φ s 𝓜 I n (2 * g) hV2 hn hna
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 0 < m + 1 := Nat.succ_pos m
  set d := 𝓜.W.natDegree with hd
  have aux_sym_4448 : d ≤ g := hB.2.2.1.1
  have hdl : 𝓜.dl.totalDegree ≤ g := hB.2.1.1
  obtain ⟨h_step_16038, hPb⟩ := aux_le_lem_9621 aux_sym_5024 aux_sym_4448 hE
  set b := G (2 * g) with hb
  set w : ℝ := (p : ℝ) / (p : ℝ) ^ (m + 1) with hw
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := by
    rw [hw, div_le_one (by positivity)]
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ (m + 1) := pow_le_pow_right₀ hp1 (by omega)
  have hX : ∀ {ι : Type} (i : ι),
      (X (AuxNs4816.auxDef_8925 hm1 i) : AuxStruct4 (aux_sym_7932 p) fun _ : ι => m + 1) ∈ submoduleDef_45 p _ _ 1 w :=
    fun i => by
      rw [hw, ← AuxNs4816.aux_eq_lem_6738 (p := p) hm1 i]
      exact AuxNs4816.aux_mem_lem_2330 _
  obtain ⟨a₁, a₂, b₁, e₁, hK⟩ := h_step_24148
  set h_step_18666 : AuxStruct4 (aux_sym_7932 p) (fun _ : Φ => m + 1) :=
    X (AuxNs4816.auxDef_8925 hm1 a₁) - X (AuxNs4816.auxDef_8925 hm1 a₂) with h_step_2881
  have h_step_44774 : h_step_18666 ∈ submoduleDef_45 p _ _ 1 w := Submodule.sub_mem _ (hX a₁) (hX a₂)
  have hQ : ∀ i : Fin d,
      P * h_step_18666 ^ (i : ℕ) ∈ submoduleDef_45 p (fun _ : Φ => m + 1) (aux_sym_7932 p) 1 ((2 * g : ℕ) : ℝ) := fun i => by
    refine AuxNs4816.aux_mem_lem_262 ?_ (aux_sym_3570 hP (aux_mem_lem_1507 h_step_44774 i))
    have hi : ((i : ℕ) : ℝ) ≤ g := by exact_mod_cast (i.2.le.trans aux_sym_4448)
    have : ((i : ℕ) : ℝ) * w ≤ g := (mul_le_of_le_one_right (by positivity) hw1).trans hi
    push_cast
    linarith
  choose M h_step_33150 h_step_14710 using fun i : Fin d => aux_sym_5952 p c hc (P * h_step_18666 ^ (i : ℕ)) (hQ i)
  simp only [Nat.add_sub_cancel] at h_step_14710
  obtain ⟨aux_sym_10006, h_step_24407⟩ : ∃ aux_sym_10006 : Matrix (Fin d) (Fin d) (AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => m + 1),
      ∀ i j, M i j = aux_sym_10006 i j :=
    ⟨Matrix.of M, fun _ _ => rfl⟩
  simp only [h_step_24407] at h_step_33150 h_step_14710
  let pull : (AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => m + 1) →ₐ[aux_sym_7932 p] AuxStruct4 (aux_sym_7932 p) fun _ : Φ => m + 1 :=
    aeval fun u => X (AuxNs4816.auxDef_13815 (𝓜.fr 𝓜.root) u)
  have h_step_16316 : ∀ (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] (T : aux_sym_3628 p (Fin s) S)
      (Θ : WittVector p S) (v : aux_sym_3628 p Φ S), AuxNs2342 𝓜 p c T Θ v →
      (∀ Q, ev (aux_sym_7932 p) _ v (pull Q) = ev (aux_sym_7932 p) _ T Q) ∧ ev (aux_sym_7932 p) _ v h_step_18666 = Θ.coeff 0 := by
    intro S _ _ T Θ v aux_sym_2202
    have h_step_32556 : mvpolyIdealAevalDef_2 I fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g) :=
      AuxNs4816.of_mvpoly_ideal_lem_25 (WittVector.map (algebraMap (aux_sym_7932 p) S)) hc
    have hH := hM (WittVector p S) _ T Θ v h_step_32556 aux_sym_2202.1 aux_sym_2202.2.1 aux_sym_2202.2.2
    have hK' := hK (WittVector p S) _ T Θ v h_step_32556 aux_sym_2202.1 aux_sym_2202.2.1 aux_sym_2202.2.2
    refine ⟨fun Q => ?_, ?_⟩
    · have h : (ev (aux_sym_7932 p) (fun _ : Φ => m + 1) v).comp pull = ev (aux_sym_7932 p) _ T :=
        MvPolynomial.algHom_ext fun u => by
          simp only [AlgHom.comp_apply, pull, aeval_X]
          rw [aux_lem_23598, aux_lem_23598]
          exact congrArg (fun z => WittVector.coeff z u.1.2) (hH.2.2.1 u.1.1)
      exact DFunLike.congr_fun h Q
    · rw [h_step_2881, map_sub, aux_lem_23598, aux_lem_23598, ← hK'.1, ← WittVector.constantCoeff_apply, map_sub]
      rfl
  set δ := AuxNs4816.aux_decl_236 p (m + 1) hm1 c 𝓜.dl with hδ
  have h_step_5429 : ∀ (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] (T : aux_sym_3628 p (Fin s) S) (Θ : WittVector p S)
      (v : aux_sym_3628 p Φ S), AuxNs2342 𝓜 p c T Θ v → IsUnit (ev (aux_sym_7932 p) _ T δ) := fun S _ _ T Θ v aux_sym_2202 => by
    rw [hδ, AuxNs4816.coeff_of_mvpoly_lem_26]
    exact aux_sym_2202.1.map (WittVector.constantCoeff (p := p) (R := S))
  by_cases aux_sym_6035 : δ = 0
  · refine ⟨1, AuxNs4816.aux_mem_lem_262
      (by positivity) AuxNs4816.aux_mem_lem_2416, 0, Submodule.zero_mem _, one_ne_zero, ?_⟩
    intro S _ _ T Θ v aux_sym_2202
    have hu := h_step_5429 S T Θ v aux_sym_2202
    rw [aux_sym_6035, map_zero] at hu
    have : Subsingleton S := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 hu)
    exact Subsingleton.elim _ _
  set χ := aux_sym_10006.charpoly with hχ
  have h_step_21211 : ∀ k, χ.coeff k ∈ submoduleDef_45 p _ _ 1 ((d : ℝ) * b) :=
    AuxNs4816.coeff_mem_of_matrix_lem aux_sym_10006 (Nat.cast_nonneg _) fun i j => h_step_33150 i j
  have h_step_16014 : δ ∈ submoduleDef_45 p _ _ 1 ((g : ℝ) * w) := by
    have h_step_47924 : δ = eval₂ (Int.castRingHom _)
        (Sum.elim
            (fun g => C ((c g).coeff 0)) fun i => X (AuxNs4816.auxDef_8925 hm1 i)) 𝓜.dl := rfl
    have h := AuxNs4816.mvpoly_eval_mem_lem (p := p) 𝓜.dl
      (Sum.elim
          (fun g => C ((c g).coeff 0)) fun i => X (AuxNs4816.auxDef_8925 hm1 i)) hw0 fun i => by
        cases i with
        | inl g => exact AuxNs4816.aux_mem_lem_262 hw0 (AuxNs4816.aux_mem_lem_2473 _)
        | inr i => exact hX i
    rw [h_step_47924]
    exact AuxNs4816.aux_mem_lem_262 (mul_le_mul_of_nonneg_right (by exact_mod_cast hdl) hw0) h
  have hpd : ∀ {x : ℝ} {Q : AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => m + 1}, Q ∈ submoduleDef_45 p _ _ 1 x →
      pull Q ∈ submoduleDef_45 p (fun _ : Φ => m + 1) (aux_sym_7932 p) 1 x := fun hQ =>
    AuxNs4816.aeval_mem_lem_6 _
        (fun u => by rw [← AuxNs4816.aux_eq_lem_14321 (𝓜.fr 𝓜.root) u]; exact AuxNs4816.aux_mem_lem_2330 _) hQ
  set AuxStruct54 := pull δ ^ (E * p ^ m) with h_step_21322
  have h_step_9188 : AuxStruct54 ∈ submoduleDef_45 p _ _ 1 ((E : ℝ) * g) := by
    refine AuxNs4816.aux_mem_lem_262 (le_of_eq ?_) (aux_mem_lem_1507 (hpd h_step_16014) (E * p ^ m))
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    rw [hw]
    field_simp
    push_cast
    ring
  set P' := -(AuxStruct54 * ∑ k ∈ Finset.range d, pull (χ.coeff (k + 1)) * (AuxStruct54 * P) ^ k) with hP'
  have h_step_53420 : P' ∈ submoduleDef_45 p _ _ 1 ((E : ℝ) * g + ((d : ℝ) * b + d * (E * g + g))) := by
    refine Submodule.neg_mem _ (aux_sym_3570 h_step_9188 (Submodule.sum_mem _ fun k hk => ?_))
    have hk : (k : ℝ) ≤ d := by exact_mod_cast (Finset.mem_range.1 hk).le
    refine AuxNs4816.aux_mem_lem_262 ?_ (aux_sym_3570 (hpd (h_step_21211 (k + 1))) (aux_mem_lem_1507 (aux_sym_3570 h_step_9188 hP) k))
    have : (0 : ℝ) ≤ E * g + g := by positivity
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hk this)
  refine ⟨χ.coeff 0, AuxNs4816.aux_mem_lem_262 (by exact_mod_cast h_step_16038) (h_step_21211 0), P',
    AuxNs4816.aux_mem_lem_262 (by exact_mod_cast (le_of_eq_of_le (by ring) hPb)) h_step_53420, ?_, ?_⟩
  · have aux_sym_6395 : aux_sym_10006.det ≠ 0 := by
      obtain ⟨aux_sym_5961, h_step_43556, aux_sym_7407, h_step_7924, h_step_73, h_step_32386⟩ := AuxNs4816.witt_localization_eq_of_mvpoly_lem 𝓜 hm1 c hM hc
      have : IsDomain (Localization.Away δ) :=
        IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors aux_sym_6035)
      have hpu := h_step_16316 _ aux_sym_5961 h_step_43556 aux_sym_7407 h_step_7924
      have aux_sym_10077 : ∀ i : Fin d, ((aux_sym_416 (fun g => WittVector.map
          (algebraMap (aux_sym_7932 p) (AdjoinRoot (AuxNs4816.aux_sym_7275 𝓜 hm1 c))) (c g)) aux_sym_5961 𝓜.dl).coeff 0
              ^
            (E * p ^ m) *
            ev (aux_sym_7932 p) _ aux_sym_7407 P) * AdjoinRoot.root _ ^ (i : ℕ) =
          ∑ j : Fin d, algebraMap (Localization.Away δ) _ (algebraMap _ _ (aux_sym_10006 i j)) *
            AdjoinRoot.root _ ^ (j : ℕ) := fun i => by
        have h := h_step_14710 i _ aux_sym_5961 h_step_43556 aux_sym_7407 h_step_7924
        rw [map_mul, map_pow, hpu.2, h_step_32386] at h
        simp only [h_step_73] at h
        rw [mul_assoc]
        exact h
      generalize h_step_241 : ((aux_sym_416 (fun g => WittVector.map
          (algebraMap (aux_sym_7932 p) (AdjoinRoot (AuxNs4816.aux_sym_7275 𝓜 hm1 c))) (c g)) aux_sym_5961 𝓜.dl).coeff 0
              ^
            (E * p ^ m) *
            ev (aux_sym_7932 p) _ aux_sym_7407 P) = aux_sym_7049 at aux_sym_10077
      have h_step_16576 := AuxNs4816.poly_lem_104 𝓜 hm1 c
      have hdim : (AdjoinRoot.powerBasis' h_step_16576).dim = d := by
        rw [AdjoinRoot.powerBasis'_dim, AuxNs4816.aux_sym_7275, (𝓜.monic.1.map _).natDegree_map,
          𝓜.monic.1.natDegree_map]
      let bs := (AdjoinRoot.powerBasis' h_step_16576).basis.reindex (finCongr hdim)
      have hbs : ∀ k : Fin d, bs k = AdjoinRoot.root _ ^ (k : ℕ) := fun k => by
        simp [bs, Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
      have h_step_47478 : Algebra.leftMulMatrix bs aux_sym_7049 =
          (aux_sym_10006.map (algebraMap _ (Localization.Away δ))).transpose := by
        ext k j
        rw [Algebra.leftMulMatrix_eq_repr_mul, hbs j, aux_sym_10077 j]
        have : ∑ l : Fin d, algebraMap (Localization.Away δ) (AdjoinRoot (AuxNs4816.aux_sym_7275 𝓜
            hm1 c))
              (algebraMap _ _ (aux_sym_10006 j l)) * AdjoinRoot.root _ ^ (l : ℕ) =
            ∑ l, (algebraMap _ (Localization.Away δ) (aux_sym_10006 j l)) • bs l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hbs l, Algebra.smul_def]
        rw [this, Module.Basis.repr_sum_self]
        rfl
      have hnorm :
          Algebra.norm (Localization.Away δ) aux_sym_7049 = algebraMap _ (Localization.Away δ) aux_sym_10006.det := by
        rw [Algebra.norm_eq_matrix_det bs, h_step_47478, Matrix.det_transpose, RingHom.map_det]
        rfl
      have aux_sym_8036 := AuxNs4816.localization_norm_ne_zero_of_witt_lem 𝓜 hm1 c aux_sym_6035 aux_sym_5961 h_step_73 aux_sym_7049 fun Ω _ _ ψ hinj => by
        have aux_sym_5060 := AuxNs4816.of_ring_hom_lem_159 𝓜 (WittVector.map (ψ : _ →+* Ω)) h_step_7924
        have hc' : (fun g => WittVector.map (ψ : _ →+* Ω)
            (WittVector.map (algebraMap (aux_sym_7932 p) (AdjoinRoot (AuxNs4816.aux_sym_7275 𝓜 hm1 c))) (c
                g))) =
            fun g => WittVector.map (algebraMap (aux_sym_7932 p) Ω) (c g) := by
          funext g
          ext j
          simp only [WittVector.map_coeff, RingHom.coe_coe, AlgHom.commutes]
        rw [hc'] at aux_sym_5060
        have hP0 := hgen Ω _ _ _ aux_sym_5060 hinj
        have h1 : ψ (ev (aux_sym_7932 p) _ aux_sym_5961 δ) =
            ev (aux_sym_7932 p) _ (fun i => WittVector.map (ψ : _ →+* Ω) (aux_sym_5961 i)) δ :=
          aux_eq_lem_16167 ψ aux_sym_5961 δ
        rw [hδ, AuxNs4816.coeff_of_mvpoly_lem_26, AuxNs4816.coeff_of_mvpoly_lem_26] at h1
        rw [← h_step_241, map_mul, map_pow, h1, aux_eq_lem_16167]
        have hu := aux_sym_5060.1.map (WittVector.constantCoeff (p := p) (R := Ω))
        exact mul_ne_zero (pow_ne_zero _ hu.ne_zero) hP0
      intro h0
      apply aux_sym_8036
      rw [hnorm, h0, map_zero]
    intro h0
    apply aux_sym_6395
    rw [Matrix.det_eq_sign_charpoly_coeff, ← hχ, h0, mul_zero]
  · intro S _ _ T Θ v aux_sym_2202
    obtain ⟨aux_sym_3375, h_step_11845⟩ := h_step_16316 S T Θ v aux_sym_2202
    have h_step_47960 : ev (aux_sym_7932 p) _ v AuxStruct54 =
        (aux_sym_416 (fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) := by
      rw [h_step_21322, map_pow, aux_sym_3375, hδ, AuxNs4816.coeff_of_mvpoly_lem_26]
    have aux_sym_10077 : ∀ i : Fin d, ∑ j, ev (aux_sym_7932 p) _ T (aux_sym_10006 i j) * Θ.coeff 0 ^ (j : ℕ) =
        ((aux_sym_416 (fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) *
          ev (aux_sym_7932 p) _ v P) * Θ.coeff 0 ^ (i : ℕ) := fun i => by
      rw [← h_step_14710 i S T Θ v aux_sym_2202, map_mul, map_pow, h_step_11845]
      ring
    generalize (aux_sym_416
        (fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)) T 𝓜.dl).coeff 0 ^
        (E * p ^ m) = D
      at aux_sym_10077 h_step_47960
    rcases Nat.eq_zero_or_pos d with aux_sym_6653 | h_step_21006
    · have aux_sym_6200 : 𝓜.W = 1 := (Polynomial.Monic.natDegree_eq_zero 𝓜.monic.1).1 aux_sym_6653
      have h1 := congrArg (fun z : WittVector p S => z.coeff 0) aux_sym_2202.2.1
      simp only [aux_sym_6200, mvpolyPolyEvalDef_8, Polynomial.eval₂_one, WittVector.one_coeff_zero,
        WittVector.zero_coeff] at h1
      have : Subsingleton S := subsingleton_of_zero_eq_one h1.symm
      exact Subsingleton.elim _ _
    set w' : Fin d → S := fun j => Θ.coeff 0 ^ (j : ℕ) with hw'
    have aux_sym_7047 : (aux_sym_10006.map (ev (aux_sym_7932 p) (fun _ : Fin s => m + 1) T).toRingHom).mulVec w' =
        (D * ev (aux_sym_7932 p) _ v P) • w' := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hw']
      exact aux_sym_10077 i
    have h_step_34840 := AuxNs4816.poly_matrix_eq_lem _ w' _ aux_sym_7047
      (aux_sym_10006.map (ev (aux_sym_7932 p) (fun _ : Fin s => m + 1) T).toRingHom).charpoly
    rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec, Matrix.charpoly_map] at h_step_34840
    have h0 := congrFun h_step_34840 ⟨0, h_step_21006⟩
    have hlt : (χ.map (ev (aux_sym_7932 p) (fun _ : Fin s => m + 1) T).toRingHom).natDegree < d + 1 :=
      lt_of_le_of_lt Polynomial.natDegree_map_le
        (by rw [hχ, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)
    rw [← hχ] at h0
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, hw', pow_zero, mul_one] at h0
    rw [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ'] at h0
    simp only [Polynomial.coeff_map, pow_zero, mul_one, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at h0
    have hs : ∑ k ∈ Finset.range d,
        ev (aux_sym_7932 p) _ T (χ.coeff (k + 1)) * (D * ev (aux_sym_7932 p) _ v P) ^ (k + 1) =
        (D * ev (aux_sym_7932 p) _ v P) *
          ∑ k ∈ Finset.range d, ev (aux_sym_7932 p) _ T (χ.coeff (k + 1)) * (D * ev (aux_sym_7932 p) _ v P) ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hP']
    simp only [map_neg, map_mul, map_sum, map_pow, aux_sym_3375, h_step_47960]
    linear_combination (-1 : S) * h0 - hs

end Main

end aux_sym_4781.aux_sym_9190.AuxNs896
