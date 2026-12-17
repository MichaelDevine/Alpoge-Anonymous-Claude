module
public import Proofs.MvPolynomial.MvpolyPolyPrime

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs3439

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

private theorem aux_eq_zero_lem_1329 {𝒞 : Cone} {p : ℕ} (hp : 0 < p)
    {v : aux_sym_384 𝒞.depth} (aux_sym_6589 : 𝒞.aux_sym_257 v.1.1 * p ^ v.1.2 = 0) :
    ∃ y, 𝒞.wt y = 0 ∧ v = aux_decl_236 𝒞 (.inr y) := by
  rcases aux_sym_7603 v with ⟨l | y, rfl⟩ | ⟨m, rfl⟩
  · simp [aux_decl_236, Cone.aux_sym_257] at aux_sym_6589
  · exact ⟨y, by simpa [aux_decl_236, Cone.aux_sym_257] using aux_sym_6589, rfl⟩
  · simp [auxDef_6998, Cone.aux_sym_257, hp.ne'] at aux_sym_6589

theorem aux_lem_18800 : auxDef_6419 := by
  classical
  intro h_step_7053 aux_sym_1113 𝒞 c ⟨q, hq, hc⟩ p _ k D _ x g w P hx hP
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let aux_sym_9275 : aux_sym_384 𝒞.depth → Polynomial ℤ :=
    fun v => Sum.elim (fun _ => 1) (fun y => (q y).map constantCoeff) v.1.1
  let s := (Finset.univ.filter (𝒞.wt · = 0)).image fun y => aux_decl_236 𝒞 (.inr y)
  have hs : ∀ v : aux_sym_384 𝒞.depth, 𝒞.aux_sym_257 v.1.1 * p ^ v.1.2 = 0 →
      v ∈ s ∧ (aux_sym_9275 v).Monic ∧ v.1.2 = 0 := by
    intro v aux_sym_6589
    obtain ⟨y, hy, rfl⟩ := aux_eq_zero_lem_1329 hp aux_sym_6589
    exact ⟨Finset.mem_image_of_mem _ (by simpa using hy), (hq y hy).1.map _, rfl⟩
  choose P' hhom aux_sym_8921 h_step_21305 aux_sym_1515 using fun f =>
    h_step_7053 _ k _ (fun v => v.1.2) aux_sym_9275 s hs w (P f) (hP.homogeneous f)
  have hsum : ∑ v ∈ s, (aux_sym_9275 v).natDegree ≤ c := by
    simp only [s]
    rw [Finset.sum_image fun _ _ _ _ h => Sum.inr_injective (aux_injective_lem_325 𝒞 h)]
    exact (Finset.sum_le_sum fun y _ => Polynomial.natDegree_map_le).trans hc
  have aux_sym_398 : ∀ (S : Type) [CommRing S] [Algebra k S] (y : aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) S),
      (∀ G ∈ 𝒞.I, aeval (fun l => (y l).coeff 0) G = 0) →
        ∀ f, ev k _ y (P' f) = ev k _ y (P f) := by
    intro S _ _ y hy f
    rw [ev]
    refine aux_sym_1515 f S _ fun v aux_sym_6589 => ?_
    obtain ⟨z, hz, rfl⟩ := aux_eq_zero_lem_1329 hp aux_sym_6589
    exact aux_sym_1113 𝒞 z (q z) hz (hq z hz).2 S _ hy
  have aux_sym_2202 : ∀ (S : Type) [CommRing S] (y : aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.aux_decl_954 y →
      ∀ G ∈ 𝒞.I, aeval (fun l => (y l).coeff 0) G = 0 :=
    fun _ _ _ hy G hG => coeff_aeval_eq_zero_of_mvpoly_lem_3 (hy.1 G hG)
  refine ⟨P', ⟨hhom, fun f => (h_step_21305 f).trans (hP.aux_sym_10940 f), fun j => ?_, ?_, ?_⟩,
    fun f => (aux_sym_8921 f).trans (Nat.add_le_add_left hsum w)⟩
  · obtain ⟨f, hf⟩ := hP.exists_ne_zero j
    exact ⟨f, by rwa [aux_sym_398 k (x j) (aux_sym_2202 k _ (hx j))]⟩
  · intro S _ _ y hy f f'
    rw [aux_sym_398 S y (aux_sym_2202 S y hy), aux_sym_398 S y (aux_sym_2202 S y hy)]
    exact hP.cross S y hy f f'
  · intro S _ _ y hy f t ht
    rw [aux_sym_398 S _ (by simpa only [coeff_eq_of_witt_lem_39 ht] using aux_sym_2202 S y hy), aux_sym_398 S y (aux_sym_2202 S y hy)]
    exact hP.scale S y hy f t ht

end aux_sym_5167.aux_sym_6953.AuxNs3439
