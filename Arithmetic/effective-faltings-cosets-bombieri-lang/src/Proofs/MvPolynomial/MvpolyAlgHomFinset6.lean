module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace35

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs4442
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem aux_sym_10023 {g : ℕ} {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (h : aux_sym_388 g P) : aux_sym_388 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using h.2

private theorem mvpoly_lem_226 {g : ℕ} {σ : Type} (i : σ) (hg : 1 ≤ g) : aux_sym_388 g (X i : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X]; exact hg, by rw [support_X]; simp [Nat.one_le_two_pow]⟩

private theorem aux_sym_413 {g : ℕ} {σ : Type} : aux_sym_388 g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp [Nat.one_le_two_pow]⟩

private theorem of_mvpoly_lem_444 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem aux_sym_3933 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by omega : b < b + 2) ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem aux_sym_582 {G : ℕ → ℕ} (hG : aux_sym_8606 G) : ∀ n b, n + b ≤ G^[n] b
  | 0, b => by simp
  | n + 1, b => by
    rw [Function.iterate_succ_apply]
    have := aux_sym_582 hG n (G b)
    have := aux_sym_3933 hG b
    omega

private theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {n m : ℕ} (h : n ≤ m) (b : ℕ) : G^[n] b ≤ G^[m] b :=
  Function.monotone_iterate_of_id_le (fun x => (aux_sym_3933 hG x).le) h b

private theorem aux_le_lem_10398 {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') {n : ℕ} (hn : n ≤ 99) (b : ℕ) :
    G^[n] b ≤ G' b := by
  have h := aux_sym_5952.2 b
  rw [Function.iterate_one] at h
  refine le_trans (aux_le_lem_5421 aux_sym_5952.1 ?_ b) h
  have := aux_sym_582 aux_sym_5952.1 99 b
  omega

private theorem alg_hom_aeval_eq_of_mvpoly_lem {γ k K : Type} [Field k] [Field K] [Algebra k K] {c : γ → k} {r : ℕ}
    (x : Fin (r + 1) → K) (q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ) :
    aeval x (aeval (Sum.elim (fun j => C (c j)) X) q) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.AuxNs1344 o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem aux_sym_10705 {τ R : Type} [CommRing R] {y : τ → R} {x : R} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, of_mvpoly_lem_444 h hb, he⟩

def auxDef_3569 (hΦ : Φ.AuxNs3915 g c U T) : AuxNs1828 where
  K := K
  τ := U ⊕ T
  y := finsetDef_443 c U ξ T
  indep := hΦ.2.2.2.2.1

theorem alg_hom_lem_79 (hΦ : Φ.AuxNs3915 g c U T) (j : γ) :
    aux_sym_9536 g (finsetDef_443 c U ξ T) (algebraMap k K (c j)) := by
  obtain ⟨H, h0, hb, he⟩ := hΦ.2.2.2.2.2.1 j
  have hf : Function.Injective (Option.map (Sum.inl : U → U ⊕ T)) := Option.map_injective Sum.inl_injective
  refine ⟨rename (Option.map Sum.inl) H, fun h => h0 (rename_injective _ hf (by simpa using h)),
    aux_sym_10023 hf hb, ?_⟩
  have hc : (fun o : Option (U ⊕ T) => o.elim (algebraMap k K (c j)) (finsetDef_443 c U ξ T)) ∘ Option.map Sum.inl =
      algebraMap k K ∘ fun o : Option U => o.elim (c j) fun j : U => c j := by
    funext o; cases o <;> rfl
  rw [aeval_rename, hc, aeval_algebraMap_apply, he, map_zero]

theorem aux_lem_2721 {G : ℕ → ℕ} (hT : AuxNs210 G) (hΦ : Φ.AuxNs3915 g c U T) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (l : Fin (r + 1)) : aux_sym_9536 (G g) (finsetDef_443 c U ξ T) (ξ l / ξ b) := by
  have hg : 1 ≤ g := by have := hΦ.2.1; omega
  have hq : AuxNs6360 g ξ (ξ l / ξ b) :=
    ⟨X l, X b, mvpoly_lem_226 l hg, mvpoly_lem_226 b hg, by rw [aeval_X]; exact hb, by rw [aeval_X, aeval_X, mul_div_cancel₀ _ hb]⟩
  exact (hT.1.2.1 (auxDef_3569 hΦ) g (Fin (r + 1))).1 ξ (ξ l / ξ b) (fun l => (hΦ.2.2.2.2.2.2 l).1) hq

theorem aeval_of_mvpoly_lem_77 {G : ℕ → ℕ} (hT : AuxNs210 G) (hG : aux_sym_8606 G) (hΦ : Φ.AuxNs3915 g c U T) {b : Fin (r + 1)}
    (hb : ξ b ≠ 0) {p : MvPolynomial (Fin (r + 1)) k} (hp : mvpolyAevalDef_56 g c p) :
    aux_sym_9536 (G (G g)) (finsetDef_443 c U ξ T) (aeval (fun l => ξ l / ξ b) p) := by
  obtain ⟨q, hq, rfl⟩ := hp
  have hle : g ≤ G g := (aux_sym_3933 hG g).le
  rw [alg_hom_aeval_eq_of_mvpoly_lem]
  set w : γ ⊕ Fin (r + 1) → K := Sum.elim (fun j => algebraMap k K (c j)) fun l => ξ l / ξ b
  have hw : AuxNs6360 (G g) w (aeval w q) :=
    ⟨q, 1, of_mvpoly_lem_444 hle hq, aux_sym_413, by rw [map_one]; exact one_ne_zero, by rw [map_one, one_mul]⟩
  refine (hT.1.2.1 (auxDef_3569 hΦ) (G g) (γ ⊕ Fin (r + 1))).1 w _ ?_ hw
  rintro (j | l)
  · exact aux_sym_10705 hle (alg_hom_lem_79 hΦ j)
  · exact aux_lem_2721 hT hΦ hb l

theorem aux_le_lem_6326 {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') (g : ℕ) : G (G g) ≤ G' g :=
  aux_le_lem_10398 aux_sym_5952 (n := 2) (by omega) g

theorem aux_sym_3857 {G G' G'' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') (hJ' : AuxNs156 1 G' G'') (g : ℕ) :
    G'^[9] g ≤ G'' g ∧ G (G'^[9] g) ≤ G'' g := by
  refine ⟨aux_le_lem_10398 hJ' (by omega) g, le_trans ?_ (aux_le_lem_10398 hJ' (n := 10) (by omega) g)⟩
  rw [Function.iterate_succ_apply']
  exact (aux_le_lem_10398 aux_sym_5952 (n := 1) (by omega) _)

end AuxNs4442
end AuxNs3019.AuxNs3294
