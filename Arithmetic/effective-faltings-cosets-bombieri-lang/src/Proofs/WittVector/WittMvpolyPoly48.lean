module
public import Proofs.WittVector.WittMvpolyPolyEq28

@[expose] public section

noncomputable section
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.Core
namespace aux_sym_5167.aux_sym_10678.AuxNs5246

def logDef_106 (s g ρ aux_sym_6050 : ℕ) : ℕ := Nat.log 2 (100 * aux_sym_6050 * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s) + 1

theorem aux_lt_lem_103 (s g ρ aux_sym_6050 : ℕ) :
    100 * aux_sym_6050 * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ logDef_106 s g ρ aux_sym_6050 :=
  Nat.lt_pow_succ_log_self (by norm_num) _

theorem option_mem_of_ring_hom_prime_lem {γ Φ B : Type} {s A l c W D₀ g ρ m : ℕ} (𝓜 : AuxNs400 γ s Φ B) (𝒜 : optionDef_135 γ Φ B s A)
    (hA : mvpolyPolyAlgHomDef_33 𝓜 l c W D₀ 𝒜) (κ : γ → ℤ) (hκ : 𝓜.AuxNs1608 κ) (p : ℕ) [Fact p.Prime] {𝒜' : Type}
    [CommRing 𝒜'] (M : AuxNs6115 ℤ 𝒜' s g ρ Φ B) (hfr : ∀ β i, M.fr β i = 𝓜.fr β i) (aux_sym_5102 : M.root = 𝓜.root)
    (h_step_22666 : ∀ β, M.aux_decl_26 β = M.gen (𝓜.aux_sym_4184 β))
    (hχ : ∀ (S : Type) [CommRing S] (T : Fin s → TruncatedWittVector p (m + 1) S)
      (Θ : TruncatedWittVector p (m + 1) S), IsUnit (aux_sym_3563 κ T 𝓜.dl) → aux_sym_7206 κ T Θ 𝓜.W = 0 →
      ∃ χ : 𝒜' →+* TruncatedWittVector p (m + 1) S, (∀ i, χ (M.gen (𝓜.fr 𝓜.root i)) = T i) ∧
        ∀ f, aux_sym_3563 κ T 𝓜.dl * χ (M.gen f) = aux_sym_7206 κ T Θ (𝓜.el f))
    (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin s => m + 1) (f : AuxNs2085 B s A) (κ' : ℕ)
    (hloc : M.auxDef_8931 p (aux_sym_1256.aux_sym_7932 p) (Int.castRingHom _) l m (D₀ * p ^ m) κ' Q f.1 f.aux_decl_961 f.aux_decl_401
      (f.sumDef_49 l c W * p ^ m)) :
    ∃ R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1,
      R ∈ submoduleDef_45 p _ _ 1 ((1 * ((D₀ * p ^ m : ℕ) : ℝ) + κ') / (p : ℝ) ^ m) ∧
      R ∈ submoduleDef_45 p _ _ (Sum.elim 0 1) ((0 * ((D₀ * p ^ m : ℕ) : ℝ) + κ') / (p : ℝ) ^ m) ∧
      𝒜.AuxNs781 κ p (m + 1) f Q R := by
  obtain ⟨aux_sym_3505, h_step_30612, h_step_31924, h_step_24145⟩ := hloc
  refine ⟨mvpolyCoeffFinsuppDef_7 (D₀ * p ^ m) aux_sym_3505, mem_of_mvpoly_prime_lem_6 p _ _ aux_sym_3505 h_step_30612 h_step_31924 1 1 le_rfl (fun _ => rfl)
    (fun _ => ⟨zero_le_one, le_rfl⟩), mem_of_mvpoly_prime_lem_6 p _ _ aux_sym_3505 h_step_30612 h_step_31924 (Sum.elim 0 1) 0 zero_le_one
    (fun _ => rfl) (fun _ => ⟨zero_le_one, le_rfl⟩), ?_⟩
  intro S _ _ x Θ Y Z β hD hW hY aux_sym_5944 hβ
  have hD0 : IsUnit (aux_sym_3563 κ (fun v => (x v).coeff 0) 𝒜.D) := by rwa [← coeff_eq_of_witt_mvpoly_lem_6]
  obtain ⟨hu0, aux_sym_706⟩ := hA.2.2.2.2 κ S (fun v => (x v).coeff 0) (Θ.coeff 0)
  obtain ⟨h_step_27451, hx0⟩ := hu0.1 hD0
  obtain ⟨aux_sym_8671, aux_sym_10340, aux_sym_7506, h_step_16371, h_step_2588, aux_sym_2306⟩ := aux_sym_706 f
  have h_step_30850 : aux_sym_7206 κ (fun i => (x (.inl i)).coeff 0) (Θ.coeff 0) 𝓜.W = 0 := by
    have h := hW 0 (Nat.succ_pos m)
    rw [coeff_eq_of_witt_mvpoly_lem_5, hA.2.1, mvpoly_alg_hom_of_poly_lem_4, WittVector.zero_coeff] at h
    exact h
  have h_step_21322 : IsUnit (aux_sym_3563 κ (fun v => WittVector.truncate (m + 1) (x v)) 𝒜.D) := by
    rw [← eq_of_mvpoly_ring_hom_lem_2]
    exact witt_of_coeff_lem_3 (K := aux_sym_1256.aux_sym_7932 p) m hD
  obtain ⟨hut, hft⟩ := hA.2.2.2.2 κ (TruncatedWittVector p (m + 1) S) (fun v => WittVector.truncate (m + 1) (x v))
    (WittVector.truncate (m + 1) Θ)
  obtain ⟨h_step_12620, -⟩ := hut.1 h_step_21322
  obtain ⟨-, -, -, -, aux_sym_3765, h_step_30047⟩ := hft f
  have h_step_25290 : aux_sym_7206 κ (fun i => WittVector.truncate (m + 1) (x (.inl i))) (WittVector.truncate (m + 1) Θ) 𝓜.W = 0 := by
    have h := witt_eq_lem_21 hW
    rw [eq_of_mvpoly_poly_lem_47, map_zero, hA.2.1, mvpoly_alg_hom_of_poly_lem_4] at h
    exact h
  obtain ⟨χ, h_step_40132, h_step_18204⟩ := hχ S (fun i => WittVector.truncate (m + 1) (x (.inl i))) (WittVector.truncate (m + 1) Θ)
    h_step_12620 h_step_25290
  have hG : ∀ a, aux_sym_3563 κ (fun i => (x (.inl i)).coeff 0) 𝓜.dl * (χ (M.gen a)).coeff 0 =
      aux_sym_7206 κ (fun i => (x (.inl i)).coeff 0) (Θ.coeff 0) (𝓜.el a) := by
    intro a
    have h := congrArg (fun y => TruncatedWittVector.coeff 0 y) (h_step_18204 a)
    simp only [coeff_eq_lem_163] at h
    rw [← eq_of_mvpoly_ring_hom_lem_2 (WittVector.truncate (m + 1)) κ (fun i => x (.inl i)) 𝓜.dl,
      ← eq_of_mvpoly_poly_lem_47 (WittVector.truncate (m + 1)) κ (fun i => x (.inl i)) Θ (𝓜.el a), witt_coeff_eq_lem_39,
      witt_coeff_eq_lem_39, coeff_eq_of_witt_mvpoly_lem_6, coeff_eq_of_witt_mvpoly_lem_5] at h
    exact h
  obtain ⟨-, hinv, -⟩ := hκ S (fun i => (x (.inl i)).coeff 0) (Θ.coeff 0) (fun a => (χ (M.gen a)).coeff 0) h_step_27451 h_step_30850 hG
  have h_step_33655 : ∀ i, aux_sym_3563 κ (fun v => (x v).coeff 0) 𝒜.D * Y i =
      aux_sym_7206 κ (fun v => (x v).coeff 0) (Θ.coeff 0) (𝒜.y f i) := by
    intro i
    have h := hY i
    rwa [coeff_eq_of_witt_mvpoly_lem_6, coeff_eq_of_witt_mvpoly_lem_5] at h
  have h_step_1054 : ∀ i, aux_sym_3563 κ (fun v => (x v).coeff 0) 𝒜.D * (Z i).coeff 0 =
      aux_sym_7206 κ (fun v => (x v).coeff 0) (aux_sym_7206 κ (fun v => (x v).coeff 0) (Θ.coeff 0) (𝒜.aux_sym_5344 f i)) (𝒜.aux_sym_5578 f i) := by
    intro i
    have h := aux_sym_5944 i 0 (Nat.succ_pos m)
    rwa [WittVector.mul_coeff_zero, coeff_eq_of_witt_mvpoly_lem_6, coeff_eq_of_witt_mvpoly_lem_5, coeff_eq_of_witt_mvpoly_lem_5] at h
  have h_step_5775 : (Z none).coeff 0 = (x (.inr (f, false))).coeff 0 := by
    have h := h_step_1054 none
    rw [(hA.2.2.1 f).2, aux_eq_zero_lem_1662] at h
    exact aux_eq_lem_14474 hD0 h h_step_2588
  have h_step_28320 : Y (.inr (.inl ())) = (x (.inr (f, true))).coeff 0 := aux_eq_lem_14474 hD0 (h_step_33655 _) aux_sym_10340
  have h_step_46113 : ∀ a, Y (.inl a) = (x (.inr (f, true))).coeff 0 * (χ (M.gen a)).coeff 0 :=
    fun a => aux_eq_lem_10499 hD0 h_step_27451 (h_step_33655 _) (aux_sym_8671 a) (hG a)
  have h_step_45916 : (x (.inr (f, true))).coeff 0 ^ D₀ * (x (.inr (f, false))).coeff 0 ^ f.sumDef_49 l c W * β =
      (χ (M.gen (𝓜.aux_sym_4184 f.1))).coeff 0 ^ l := by
    have h := hβ
    rw [coeff_eq_of_witt_mvpoly_lem_6, coeff_eq_of_witt_mvpoly_lem_5] at h
    exact aux_eq_lem_3939 hD0 h_step_27451 h h_step_16371 (hG _)
  have ht : ∀ i, Y (.inr (.inr i)) * (Z (some i)).coeff 0 = (Z none).coeff 0 ^ f.aux_decl_401 := by
    intro i
    have hz := h_step_1054 (some i)
    rw [(hA.2.2.2.1 f i).2, mvpoly_alg_hom_of_poly_lem_4] at hz
    rw [h_step_5775]
    exact aux_eq_lem_10510 (by omega) hD0 h_step_27451 (hx0 _) (h_step_33655 _) (aux_sym_7506 i) hz (aux_sym_2306 i _) (hG _) (hG _)
      (hinv _).1
  have h_step_15310 : WittVector.truncate (m + 1) (Z none) = WittVector.truncate (m + 1) (x (.inr (f, false))) := by
    have h := witt_eq_lem_21 (aux_sym_5944 none)
    rw [(hA.2.2.1 f).2, aux_eq_zero_lem_1662, map_mul, eq_of_mvpoly_ring_hom_lem_2, eq_of_mvpoly_poly_lem_47, map_zero] at h
    exact aux_eq_lem_14474 h_step_21322 h aux_sym_3765
  have hd : ∀ i, χ (M.gen (M.fr f.1 i)) * WittVector.truncate (m + 1) (Z none) ^ (-f.aux_decl_961 i).toNat =
      WittVector.truncate (m + 1) (Z none ^ (f.aux_decl_961 i).toNat * Z (some i)) := by
    intro i
    have h := witt_eq_lem_21 (aux_sym_5944 (some i))
    rw [(hA.2.2.2.1 f i).2, map_mul, eq_of_mvpoly_ring_hom_lem_2, eq_of_mvpoly_poly_lem_47, eq_of_mvpoly_poly_lem_47, mvpoly_alg_hom_of_poly_lem_4] at h
    rw [hfr, map_mul, map_pow, h_step_15310]
    exact aux_eq_lem_15501 h_step_21322 h_step_12620 h (h_step_30047 i _) (h_step_18204 _)
  have hσ : ∀ c, χ (algebraMap ℤ 𝒜' c) = WittVector.truncate (m + 1)
      (WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) S) ((Int.castRingHom (WittVector p (aux_sym_1256.aux_sym_7932 p))) c)) :=
    fun c => by simp
  have h_step_7688 := h_step_24145 S χ (Z none) (fun i => Z (some i)) (fun i => Y (.inr (.inr i))) hσ (h_step_5775 ▸ hx0 _) ht hd
  have hQx : ev (aux_sym_1256.aux_sym_7932 p) _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q =
      ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => x (.inl l)) Q :=
    eq_of_coeff_lem_6 (fun i j hj => by rw [aux_sym_5102, hfr, h_step_40132, witt_coeff_eq_lem_42 _ hj]) Q
  rw [hQx, h_step_22666, h_step_5775] at h_step_7688
  have h_step_2668 : (WittVector.teichmuller p (Y (.inr (.inl ())))).coeff 0 = (x (.inr (f, true))).coeff 0 := by
    rw [WittVector.teichmuller_coeff_zero, h_step_28320]
  have hR : ev (aux_sym_1256.aux_sym_7932 p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) (mvpolyCoeffFinsuppDef_7 (D₀ * p ^ m) aux_sym_3505) =
      (x (.inr (f, true))).coeff 0 ^ (D₀ * p ^ m) * aeval (Sum.elim (fun a => (χ (M.gen a)).coeff 0)
        (wittCoeffDef_9 p (Z none) (fun i => Z (some i)) fun i => Y (.inr (.inr i)))) aux_sym_3505 := by
    simp only [ev]
    rw [aeval_eq_of_mvpoly_option_lem_9 (D₀ * p ^ m) aux_sym_3505 h_step_30612 _ (fun a => (χ (M.gen a)).coeff 0)
      (wittCoeffDef_9 p (Z none) (fun i => Z (some i)) fun i => Y (.inr (.inr i)))]
    · exact congrArg (· * _) (congrArg (· ^ (D₀ * p ^ m)) h_step_2668)
    · rintro (a | ⟨o, j⟩ | i)
      · show (WittVector.teichmuller p (Y (.inl a))).coeff 0 =
          (WittVector.teichmuller p (Y (.inr (.inl ())))).coeff 0 * (χ (M.gen a)).coeff 0
        rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, h_step_28320, h_step_46113]
      · cases o <;> rfl
      · show (WittVector.teichmuller p (Y (.inr (.inr i)))).coeff 0 = Y (.inr (.inr i))
        rw [WittVector.teichmuller_coeff_zero]
  rw [hR, Nat.add_sub_cancel]
  exact aux_eq_lem_2271 (hx0 _) h_step_7688 h_step_45916

end aux_sym_5167.aux_sym_10678.AuxNs5246

theorem aux_sym_5167.aux_sym_10678.AuxNs5246.aux_lem_18901 : aux_sym_5167.aux_sym_10678.AuxNs5246.primeDef_157 := by
  intro hU h_step_51169 γ Φ B _ _ _ s 𝓜 hs
  obtain ⟨g, -, hUg⟩ := hU γ Φ B s 𝓜
  set c' := logDef_106 s g 𝓜.W.natDegree (Fintype.card B)
  have hc' : 1 ≤ c' := by
    show 1 ≤ logDef_106 s g 𝓜.W.natDegree (Fintype.card B)
    unfold logDef_106
    omega
  refine ⟨4 * c', 27 * g * s ^ 2 * (4 * c'), by omega, fun l A 𝒜 hA κ hκ p _ hp h_step_35244 => ?_⟩
  obtain ⟨𝒜', _, M, hfr, aux_sym_5102, h_step_22666, hχ⟩ := hUg κ hκ
  have : DecidableEq B := Classical.decEq B
  obtain ⟨Q, h_step_17208, h_step_21559, h_step_37742⟩ := h_step_51169 p ℤ 𝒜' Φ B s g 𝓜.W.natDegree l c' M (Int.castRingHom _) hs hp
    (aux_lt_lem_103 _ _ _ _)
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
