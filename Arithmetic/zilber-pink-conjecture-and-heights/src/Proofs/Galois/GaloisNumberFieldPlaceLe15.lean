module
public import Proofs.Galois.GaloisNumberFieldIdeal14
public import Proofs.Matrix.MatrixIdealEnnrealLe
public import Proofs.Galois.GaloisNumberFieldMatrix28
public import Proofs.Galois.GaloisNumberFieldPlace10

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem card_le_of_ideal_finset_lem (P : Nat.Primes) (s : Finset (aux_sym_360 L)) (hs : ∀ p ∈ s, p.1.P = P)
    (𝔓 : Ideal (𝓞 L)) : (s.filter (fun p => p.1.aux_decl_50 = 𝔓)).card ≤ aux_sym_504 L P 𝔓 := by
  classical
  rcases (s.filter (fun p => p.1.aux_decl_50 = 𝔓)).eq_empty_or_nonempty with he | ⟨⟨⟨P₀, ι₀⟩, hg₀⟩, hp₀⟩
  · rw [he]
    exact Nat.zero_le _
  rw [Finset.mem_filter] at hp₀
  obtain ⟨h_step_26625, hk⟩ := hp₀
  have hP₀ : P₀ = P := hs _ h_step_26625
  subst hP₀
  change RingHom.ker ι₀ = 𝔓 at hk
  subst hk
  haveI : Fact (P₀ : ℕ).Prime := ⟨P₀.2⟩
  let g : Fin ((RingHom.ker ι₀).inertiaDeg ℤ) → Pair (𝓞 L) := fun i =>
    ⟨P₀, (iterateFrobenius (aux_sym_7243 P₀) (P₀ : ℕ) i).comp ι₀⟩
  have h1 : (s.filter (fun p => p.1.aux_decl_50 = RingHom.ker ι₀)).card ≤ (Finset.univ.image g).card := by
    refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
    · intro p hp
      rcases p with ⟨⟨P', ι⟩, hg⟩
      simp only [Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨hps, hk'⟩ := hp
      have hP' : P' = P₀ := hs _ hps
      subst hP'
      change RingHom.ker ι = RingHom.ker ι₀ at hk'
      have hm : ι ∈ {ι' : 𝓞 L →+* AlgebraicClosure (ZMod (P' : ℕ)) | RingHom.ker ι' = RingHom.ker ι₀} := hk'
      rw [place_ring_hom_eq_lem_8 (P' : ℕ) ι₀] at hm
      obtain ⟨i, hi⟩ := hm
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨i, congrArg (Pair.mk P') hi⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
  have h2 : (Finset.univ.image g).card ≤ (RingHom.ker ι₀).inertiaDeg ℤ :=
    Finset.card_image_le.trans (by simp)
  obtain ⟨hmax, hlo⟩ := ideal_ring_hom_of_zmod_lem (L := L) (P₀ : ℕ) ι₀
  have h3 : aux_sym_504 L P₀ (RingHom.ker ι₀) = (RingHom.ker ι₀).inertiaDeg ℤ := by
    unfold aux_sym_504
    rw [← Ideal.natAbs_pow_inertiaDeg ((P₀ : ℕ) : ℤ) (RingHom.ker ι₀), Int.natAbs_natCast,
      Nat.log_pow P₀.2.one_lt]
  rw [h3]
  exact h1.trans h2

theorem aux_mem_lem_2535 (P : Nat.Primes) (p : aux_sym_360 L) (hp : p.1.P = P) : ((P : ℕ) : 𝓞 L) ∈ p.1.aux_decl_50 := by
  rcases p with ⟨⟨P', ι⟩, hg⟩
  change P' = P at hp
  subst hp
  exact ring_hom_mem_lem_6 ι

theorem ennreal_nnreal_of_matrix_lem_2 (p : aux_sym_360 L) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L))
    (S : h.W.M.Sub κ) :
    (aux_sym_504 L p.1.P p.1.aux_decl_50 : ℝ≥0∞) * (h.auxDef_10492 p).aux_sym_358 t S =
      (h.A.pl p.1.P).T.rel (h.A.aux_sym_2528 p.1.P (h.e κ' (S.map (toF t))) ⊓ (h.auxDef_2064 p).u κ')
        (matrixDef_296 (h.A.pl p.1.P).T h.ω t (h.A.aux_sym_2528 p.1.P (h.e κ S)) ⊓ (h.auxDef_2064 p).u κ') := by
  classical
  have hT : (h.A.pl p.1.P).T.AuxNs4 p.1.P := h.aux_lem_16573 p.1.P
  have hB := (h.A.fld_288 p.1.P (h.e κ S)).1
  have hBs := h.aux_lem_20121 p.1.P S
  have key : (h.auxDef_10492 p).aux_sym_358 t S = (h.auxDef_2064 p).aux_sym_10660.T'.rel (h.auxDef_1904 p (h.auxDef_2064 p).aux_sym_10660 (S.map (toF t)))
      ((h.auxDef_2064 p).aux_sym_10660.iso κ' ((((h.auxDef_2064 p).aux_sym_10660.iso κ).symm (h.auxDef_1904 p (h.auxDef_2064 p).aux_sym_10660 S)).map t)) := rfl
  rw [key, ← (h.auxDef_2064 p).aux_sym_10660.ennreal_nnreal_fld, (h.auxDef_2064 p).aux_sym_10660.matrix_fld_10,
    h.eq_of_ideal_card_lem_3 p (h.auxDef_2064 p).aux_sym_10660 (h.auxDef_2064 p).ε (h.auxDef_2064 p).hε (h.auxDef_2064 p).aux_sym_3785 (h.auxDef_2064 p).hε0
      (h.auxDef_2064 p).hu (h.auxDef_2064 p).hu' (h.auxDef_2064 p).hcard,
    h.eq_of_ideal_card_lem_3 p (h.auxDef_2064 p).aux_sym_10660 (h.auxDef_2064 p).ε (h.auxDef_2064 p).hε (h.auxDef_2064 p).aux_sym_3785 (h.auxDef_2064 p).hε0
      (h.auxDef_2064 p).hu (h.auxDef_2064 p).hu' (h.auxDef_2064 p).hcard,
    eq_of_matrix_lem_595 _ _ hT (h.auxDef_2064 p).hε (h.auxDef_2064 p).hu (h.auxDef_2064 p).hu' t _ hB.1 hBs hB.2.1]

open Classical in
def idealDef_28 (P : Nat.Primes) (hP : aux_sym_8606 L P) (𝔓 : Ideal (𝓞 L)) : ℕ → 𝓞 L :=
  if h_step_56202 : 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓 then
    haveI := h_step_56202.1
    (h.aux_decl_884 hP 𝔓 h_step_56202.2).ε
  else fun _ => 0

open Classical in
def idealDef_69 (P : Nat.Primes) (hP : aux_sym_8606 L P) (𝔓 : Ideal (𝓞 L)) :
    ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D) :=
  if h_step_56202 : 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓 then
    haveI := h_step_56202.1
    (h.aux_decl_884 hP 𝔓 h_step_56202.2).u
  else fun (κ : Type) [Fintype κ] => (h.A.pl P).T.o.pow (κ × h.D)

theorem ideal_ne_lem_5 (P : Nat.Primes) (hP : aux_sym_8606 L P) (𝔓 : Ideal (𝓞 L))
    (h_step_56202 : 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    idealDef_36 P (h.idealDef_28 P hP 𝔓) ∧ (∀ N : ℕ, h.idealDef_28 P hP 𝔓 N - 1 ∈ 𝔓 ^ N) ∧
      (∀ (N : ℕ) (𝔔 : Ideal (𝓞 L)), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → 𝔔 ≠ 𝔓 →
        h.idealDef_28 P hP 𝔓 N ∈ 𝔔 ^ N) ∧
      auxDef_8472 (h.A.pl P).T h.ω (h.idealDef_28 P hP 𝔓) (h.idealDef_69 P hP 𝔓) := by
  haveI := h_step_56202.1
  unfold idealDef_28 idealDef_69
  rw [dif_pos h_step_56202, dif_pos h_step_56202]
  exact ⟨(h.aux_decl_884 hP 𝔓 h_step_56202.2).hε, (h.aux_decl_884 hP 𝔓 h_step_56202.2).aux_sym_3785, (h.aux_decl_884 hP 𝔓 h_step_56202.2).hε0,
    (h.aux_decl_884 hP 𝔓 h_step_56202.2).hu⟩

theorem ennreal_nnreal_of_matrix_lem (P : Nat.Primes) (hP : aux_sym_8606 L P) (𝔓 : Ideal (𝓞 L)) (p : aux_sym_360 L) (hp : p.1.P = P)
    (hk : p.1.aux_decl_50 = 𝔓) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (aux_sym_504 L P 𝔓 : ℝ≥0∞) * (h.auxDef_10492 p).aux_sym_358 t S =
      (h.A.pl P).T.rel (h.A.aux_sym_2528 P (h.e κ' (S.map (toF t))) ⊓ h.idealDef_69 P hP 𝔓 κ')
        (matrixDef_296 (h.A.pl P).T h.ω t (h.A.aux_sym_2528 P (h.e κ S)) ⊓ h.idealDef_69 P hP 𝔓 κ') := by
  rcases p with ⟨⟨P', ι⟩, hg⟩
  change P' = P at hp
  subst hp
  change RingHom.ker ι = 𝔓 at hk
  subst hk
  refine (h.ennreal_nnreal_of_matrix_lem_2 ⟨⟨P', ι⟩, hg⟩ t S).trans ?_
  have h_step_56202 : (RingHom.ker ι).IsPrime ∧ ((P' : ℕ) : 𝓞 L) ∈ RingHom.ker ι :=
    ⟨RingHom.ker_isPrime ι, ring_hom_mem_lem_6 ι⟩
  unfold idealDef_69
  rw [dif_pos h_step_56202]
  rfl

theorem sum_le_of_matrix_finset_lem_2 (P : Nat.Primes) (s : Finset (aux_sym_360 L)) (hs : ∀ p ∈ s, p.1.P = P) {κ κ' : Type}
    [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    ∑ p ∈ s, (h.auxDef_10492 p).aux_sym_358 t S ≤ h.A.matrixEnnrealNnrealDef_2 P (aux_decl_305 h.ω t) (h.e κ S) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  have hP : aux_sym_8606 L P := hs p₀ hp₀ ▸ p₀.2
  have hT : (h.A.pl P).T.AuxNs4 P := h.aux_lem_16573 P
  have hB := (h.A.fld_288 P (h.e κ S)).1
  have hBs := h.aux_lem_20121 P S
  have hX := (h.A.fld_288 P (h.e κ' (S.map (toF t)))).1
  have hXs := h.aux_lem_20121 P (S.map (toF t))
  have hY : matrixDef_296 (h.A.pl P).T h.ω t (h.A.aux_sym_2528 P (h.e κ S)) ∈ (h.A.pl P).T.C (κ' × h.D) :=
    (h.A.pl P).T.matrix_fld_28 _ _ hB.1
  have h_step_28320 := of_matrix_lem_53 t hBs
  have h_step_21084 : matrixDef_296 (h.A.pl P).T h.ω t (h.A.aux_sym_2528 P (h.e κ S)) ≤ (h.A.pl P).T.o.pow (κ' × h.D) :=
    (AuxStruct26.Sub.aux_lem_91 _ hB.2.1).trans (le_of_matrix_lem_50 _)
  have key : h.A.matrixEnnrealNnrealDef_2 P (aux_decl_305 h.ω t) (h.e κ S) = (h.A.pl P).T.rel
      (h.A.aux_sym_2528 P (h.e κ' (S.map (toF t)))) (matrixDef_296 (h.A.pl P).T h.ω t (h.A.aux_sym_2528 P (h.e κ S))) := by
    unfold aux_sym_279.matrixEnnrealNnrealDef_2 matrixDef_296
    rw [h.eq_of_matrix_lem_608]
  rw [key]
  have hs' : ∀ 𝔓 ∈ s.image (fun p : aux_sym_360 L => p.1.aux_decl_50), 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓 := by
    intro 𝔓 h_step_56202
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h_step_56202
    exact ⟨aux_lem_9736 p, aux_mem_lem_2535 P p (hs p hp)⟩
  calc ∑ p ∈ s, (h.auxDef_10492 p).aux_sym_358 t S
      = ∑ 𝔓 ∈ s.image (fun p : aux_sym_360 L => p.1.aux_decl_50), ∑ p ∈ s with p.1.aux_decl_50 = 𝔓, (h.auxDef_10492 p).aux_sym_358 t S :=
        (Finset.sum_fiberwise_of_maps_to (g := fun p : aux_sym_360 L => p.1.aux_decl_50)
          (by intro p hp; exact Finset.mem_image_of_mem _ hp) _).symm
    _ ≤ ∑ 𝔓 ∈ s.image (fun p : aux_sym_360 L => p.1.aux_decl_50),
          (h.A.pl P).T.rel (h.A.aux_sym_2528 P (h.e κ' (S.map (toF t))) ⊓ h.idealDef_69 P hP 𝔓 κ')
            (matrixDef_296 (h.A.pl P).T h.ω t (h.A.aux_sym_2528 P (h.e κ S)) ⊓ h.idealDef_69 P hP 𝔓 κ') := by
        refine Finset.sum_le_sum fun 𝔓 h_step_56202 => ?_
        haveI := (hs' 𝔓 h_step_56202).1
        have aux_sym_706 : 0 < aux_sym_504 L P 𝔓 := (card_lt_of_ideal_lem 𝔓 (hs' 𝔓 h_step_56202).2).1
        have hF : ∀ p ∈ s.filter (fun p : aux_sym_360 L => p.1.aux_decl_50 = 𝔓),
            (aux_sym_504 L P 𝔓 : ℝ≥0∞) * (h.auxDef_10492 p).aux_sym_358 t S =
              (h.A.pl P).T.rel (h.A.aux_sym_2528 P (h.e κ' (S.map (toF t))) ⊓ h.idealDef_69 P hP 𝔓 κ')
                (matrixDef_296 (h.A.pl P).T h.ω t (h.A.aux_sym_2528 P (h.e κ S)) ⊓ h.idealDef_69 P hP 𝔓 κ') := by
          intro p hp
          rw [Finset.mem_filter] at hp
          exact h.ennreal_nnreal_of_matrix_lem P hP 𝔓 p (hs p hp.1) hp.2 t S
        have hcard := card_le_of_ideal_finset_lem P s hs 𝔓
        have h0 : (aux_sym_504 L P 𝔓 : ℝ≥0∞) ≠ 0 := by exact_mod_cast aux_sym_706.ne'
        have htop : (aux_sym_504 L P 𝔓 : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        have hmul : (aux_sym_504 L P 𝔓 : ℝ≥0∞) * ∑ p ∈ s with p.1.aux_decl_50 = 𝔓, (h.auxDef_10492 p).aux_sym_358 t S ≤
            (aux_sym_504 L P 𝔓 : ℝ≥0∞) * (h.A.pl P).T.rel (h.A.aux_sym_2528 P (h.e κ' (S.map (toF t))) ⊓ h.idealDef_69 P hP 𝔓 κ')
              (matrixDef_296 (h.A.pl P).T h.ω t (h.A.aux_sym_2528 P (h.e κ S)) ⊓ h.idealDef_69 P hP 𝔓 κ') := by
          rw [Finset.mul_sum, Finset.sum_congr rfl hF, Finset.sum_const, nsmul_eq_mul]
          gcongr
        calc ∑ p ∈ s with p.1.aux_decl_50 = 𝔓, (h.auxDef_10492 p).aux_sym_358 t S
            = (aux_sym_504 L P 𝔓 : ℝ≥0∞)⁻¹ * ((aux_sym_504 L P 𝔓 : ℝ≥0∞) * ∑ p ∈ s with p.1.aux_decl_50 = 𝔓, (h.auxDef_10492 p).aux_sym_358 t S) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
          _ ≤ (aux_sym_504 L P 𝔓 : ℝ≥0∞)⁻¹ * ((aux_sym_504 L P 𝔓 : ℝ≥0∞) * (h.A.pl P).T.rel (h.A.aux_sym_2528 P (h.e κ' (S.map (toF t))) ⊓ h.idealDef_69 P hP 𝔓 κ')
                (matrixDef_296 (h.A.pl P).T h.ω t (h.A.aux_sym_2528 P (h.e κ S)) ⊓ h.idealDef_69 P hP 𝔓 κ')) := by gcongr
          _ = (h.A.pl P).T.rel (h.A.aux_sym_2528 P (h.e κ' (S.map (toF t))) ⊓ h.idealDef_69 P hP 𝔓 κ')
                (matrixDef_296 (h.A.pl P).T h.ω t (h.A.aux_sym_2528 P (h.e κ S)) ⊓ h.idealDef_69 P hP 𝔓 κ') := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
    _ ≤ _ :=
        sum_le_of_ideal_finset_lem _ _ hT (fun N a ha => ideal_mem_lem_15 hP N a ha) _ hs' (h.idealDef_28 P hP)
          (fun 𝔓 h_step_56202 => (h.ideal_ne_lem_5 P hP 𝔓 (hs' 𝔓 h_step_56202)).1)
          (fun 𝔓 h_step_56202 => (h.ideal_ne_lem_5 P hP 𝔓 (hs' 𝔓 h_step_56202)).2.1)
          (fun 𝔓 h_step_56202 => (h.ideal_ne_lem_5 P hP 𝔓 (hs' 𝔓 h_step_56202)).2.2.1) (h.idealDef_69 P hP)
          (fun 𝔓 h_step_56202 => (h.ideal_ne_lem_5 P hP 𝔓 (hs' 𝔓 h_step_56202)).2.2.2) _ _ hX.1 hXs hX.2.1 hY h_step_28320 h_step_21084

end Ext

end aux_sym_9833.Field

